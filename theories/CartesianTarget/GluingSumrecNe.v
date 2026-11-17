(** The rule of [sumrec] in C5's semantic judgments (GluingSemantic.v),
    under a glued substitution, at a scrutinee that reads a neutral at a
    sum and is related to a neutral form of its instance: the [sumrec] is
    glued as a neutral [natrec] is (GluingNatrecNe.v), the reflection of
    the [sumrec] of its readbacks, the motive's being its readback under
    the variable reflected at the neutral's closure
    (GluingSumrecMotive.v), the branches' their readbacks under the
    variables reflected at that closure's parts (GluingSumrecBranch.v),
    and the parts' normal types read from their gluing
    ([gsum_inst_nfty]); reflection stands at the motive's closure under
    the scrutinee, and the result crosses to the closure of the type's
    instance along the model ([glu_along]). A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's GluingNatrecNe.v
    ([gnatrec_ne]), whose header gives the sources. C4 has no sums.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import GluingSumrecBranch GluingSumrecMotive GluingReflect GluingSumRules
  NbeNeSumrec NbeRbSum NbeRegularRead.
Import ListNotations.

(** A computation reading a neutral at a sum at the identity stage reads
    it, up to its closure, at that stage moved along the identity. *)
Lemma cneut_sum_dvar2 c e : creg c -> cneut_sum c e ->
  exists m0 A1 B1 rho1 d1, c m0 (dcomp dvar dvar) = RNe (TSum A1 B1) rho1 d1 e.
Proof.
  intros (_ & V) (m & A1 & B1 & r & d & E).
  pose proof (rrel_req _ _ (V m dvar (dcomp dvar dvar) (seq_sym _ _ (dcomp_id_l dvar)))) as Q.
  rewrite E in Q; destruct (req_ne_inv _ _ _ _ _ Q) as (r' & d' & E' & _).
  exists m, A1, B1, r', d'; exact E'.
Qed.

Section SumrecNe.
  Variables (phi : list cof) (Gamma : list ty) (A B C : ty) (l r x : tm).
  Hypotheses (WA : wf_ty phi Gamma A) (WB : wf_ty phi Gamma B) (HC : wf_ty phi (TSum A B :: Gamma) C)
    (Tl : has_ty phi (A :: Gamma) l (sumrec_inl_ty C)) (Tr : has_ty phi (B :: Gamma) r (sumrec_inr_ty C))
    (Tx : has_ty phi Gamma x (TSum A B)) (IA : gsem_ty phi Gamma A) (IB : gsem_ty phi Gamma B)
    (IC : gsem_ty phi (TSum A B :: Gamma) C)
    (Il : gsem_tm phi (A :: Gamma) l (sumrec_inl_ty C)) (Ir : gsem_tm phi (B :: Gamma) r (sumrec_inr_ty C))
    (Ix : gsem_tm phi Gamma x (TSum A B)).
  Variables (Delta : list ty) (tau : nat -> tm) (rho : cenv) (delta : stage).
  Hypothesis Hg : genv phi Gamma Delta tau rho delta.

  Local Notation A' := (ty_subst tau (ty_dsubst delta A)).
  Local Notation B' := (ty_subst tau (ty_dsubst delta B)).
  Local Notation C0 := (ty_subst (up tau) (ty_dsubst delta C)).
  Local Notation l' := (tm_subst (up tau) (tm_dsubst delta l)).
  Local Notation r' := (tm_subst (up tau) (tm_dsubst delta r)).
  Local Notation x' := (tm_subst tau (tm_dsubst delta x)).
  Local Notation X := (ceval x rho delta).
  Local Notation c := (ceval (sumrec C l r x) rho delta).

  Let Gr : cereg rho := proj1 (proj2 (proj2 (proj2 Hg))).
  Let HG : wf_ctx phi Gamma := proj1 (proj2 Hg).
  Let RX : creg X := creg_eval x _ delta Gr.
  Let Px : cper (TSum A B) rho delta X X := genv_tm_cper _ _ _ _ _ _ _ _ Tx Hg.

  (** The parts' normal types, and the sum's. *)
  Lemma gsum_inst_nfty : exists NA NB,
    nfty_of Delta A' NA /\ nfty_of Delta B' NB /\ nbety Delta (TSum A' B') (TSum NA NB).
  Proof.
    destruct IA as (lA & IA'); destruct IB as (lB & IB').
    destruct (gty_at _ _ _ _ _ _ Gr (IA' _ _ _ _ Hg)) as (PA & EA & DA & HA).
    destruct (gty_at _ _ _ _ _ _ Gr (IB' _ _ _ _ Hg)) as (PB & EB & DB & HB).
    destruct (glu_tyof _ _ _ _ _ _ _ DA Gr _ _ HA) as (NA & Ra & Na & _).
    destruct (glu_tyof _ _ _ _ _ _ _ DB Gr _ _ HB) as (NB & Rb & Nb & _).
    pose proof (W_sum _ _ _ _ WA WB) as WS.
    destruct (gsem_W_sum _ _ _ _ WS (ex_intro _ lA IA') (ex_intro _ lB IB')) as (lS & IS).
    destruct (gty_at _ _ _ _ _ _ Gr (IS _ _ _ _ Hg)) as (PS & ES & DS & HS).
    pose proof (glu_tyof _ _ _ _ _ _ _ DS Gr _ _ HS) as YS.
    exists NA, NB; split; [exact Na | split; [exact Nb |]].
    exact (proj2 (tyof_read _ _ _ _ _ _ Gr YS (crbty_sum_of _ _ _ _ _ _ (cereg_mono _ Gr) Ra Rb))).
  Qed.

  (** A scrutinee reading a neutral, related to a neutral form of its
      instance: the [sumrec] of the readbacks, reflected. *)
  Theorem gsumrec_ne e L P E : cneut_sum X e -> ne_of Delta x' e (TSum A' B') ->
    glu L (ty_subst1 x C) rho delta P E ->
    E Delta (ty_subst1 x' C0) (sumrec C0 l' r' x') c.
  Proof.
    intros Ne Hne D.
    destruct (cneut_sum_dvar2 _ _ RX Ne) as (m0 & A1 & B1 & rho1 & d1 & Eb).
    (* The readbacks of the motive and the branches, with their normal forms. *)
    destruct (gsumrec_motive _ _ _ _ _ _ WA WB HC Tx IA IB IC _ _ _ _ Hg _ _ _ _ _ _ Eb) as (TC & H0 & Nm).
    destruct (gsumrec_branch _ _ _ _ _ _ _ _ WA WB HC Tl Tr Tx IA IB IC Il Ir _ _ _ _ Hg _ _ _ _ _ _ Eb true)
      as (tl & H1 & N1).
    destruct (gsumrec_branch _ _ _ _ _ _ _ _ WA WB HC Tl Tr Tx IA IB IC Il Ir _ _ _ _ Hg _ _ _ _ _ _ Eb false)
      as (tr & H2 & N2).
    destruct gsum_inst_nfty as (NA & NB & Na & Nb & Ns).
    pose proof (no_sumrec _ _ _ _ _ _ _ _ _ _ _ _ _ Hne Na Nb Ns Nm N1 N2) as Hn.
    (* The [sumrec]'s reading. *)
    pose proof (cne_reads _ _ _ _ _ _ _ (proj1 RX) Eb) as Hb.
    pose proof (rcof_sumrec_ne C l r x rho delta dvar A1 B1 _ d1 e TC tl tr Gr
      (cereg_cne _ _ RX) (ex_intro _ m0 Hb) H0 H1 H2) as Rc.
    (* Reflection, at the motive's closure under the scrutinee. *)
    destruct IC as (lC & ICl).
    destruct (gsem_tm_inst _ _ _ _ (gsem_W_sum _ _ _ _ (W_sum _ _ _ _ WA WB) IA IB) Ix _ _ _ _ Hg) as (lu & Gu).
    pose proof (ICl _ _ _ _ (genv_cons _ _ _ _ _ _ _ _ _ _ Hg (W_sum _ _ _ _ WA WB) Px
      (genv_tm_tie _ _ _ _ _ _ _ _ Tx Hg) Gu)) as Hu.
    rewrite <- ty_subst1_up in Hu.
    pose proof (cereg_ccons _ _ RX Gr) as Gc.
    destruct (gty_at _ _ _ _ _ _ Gc Hu) as (P1 & E1 & D1 & Hp1).
    pose proof (cereg_ccons _ _ (creg_shift dvar _ RX) (cereg_shift dvar _ Gr)) as Gs.
    pose proof (ceenv_ccons _ _ _ _ (comp_eq_sym _ _ (comp_eq_shift_dvar _ RX))
      (ceenv_sym _ _ (ceenv_shift_dvar _ Gr))) as Es.
    pose proof (seq_sym _ _ (dcomp_id_l delta)) as Sd.
    pose proof (genv_tm_cper _ _ _ _ _ _ _ _ (T_sumrec _ _ _ _ _ _ _ _ HC WA WB Tl Tr Tx) Hg) as Pc.
    destruct (genv_family_at _ _ _ _ _ _ _ _ _ HC Tx Hg) as (k & C2).
    pose proof (proj1 (cper_teq _ _ _ _ _ _ _ _ _ Gr Gc (cteq_sym _ _ _ _ _ _ _ Gc Gr C2)) Pc) as Pc1.
    pose proof (glu_reflect _ _ _ _ _ _ _ _ _ _ _ (glu_ext _ _ _ _ _ _ _ _ Gc Gs Es Sd D1) Gs Hp1 Hn
      (cper_eenv _ _ _ _ _ _ _ Gc Gs Es Sd Pc1) Rc) as Hr.
    exact (glu_along _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gc Gr C2 Pc D1 D Hr).
  Qed.
End SumrecNe.

(** * Examples *)

(** [bool + bool] in the empty context has normal parts. *)
Example gsum_inst_nfty_bool rho : cereg rho ->
  exists NA NB, nfty_of [] TBool NA /\ nfty_of [] TBool NB /\ nbety [] (TSum TBool TBool) (TSum NA NB).
Proof.
  intros Gr; pose proof (W_bool [] [] (C_nil [])) as HB.
  exact (gsum_inst_nfty [] [] TBool TBool HB HB (gsem_W_bool _ _) (gsem_W_bool _ _) [] var rho dvar (genv_nil _ Gr)).
Qed.
