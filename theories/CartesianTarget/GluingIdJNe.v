(** The rule of [idJ] in C5's semantic judgments (GluingSemantic.v),
    under a glued substitution, at a scrutinee that reads a neutral at an
    identity type and is related to a neutral form of its instance: the
    [idJ] is glued as a neutral [sumrec] is (GluingSumrecNe.v), the
    reflection of the [idJ] of its readbacks, the motive's being its
    readback under the variable [vsing] reflects and the base case's its
    readback at the motive under the pair of the neutral's right end and
    its reflexivity (GluingIdJMotive.v), and the endpoints' type's and
    endpoints' normal forms read from their gluing ([gid_inst_nf]).
    Reflection stands at the motive's closure under the pair of the
    neutral's left end and the scrutinee (NbeNeIdJ.v's [rcof_idJ_ne]),
    related in the model to the pair of the identity type's left end
    and the scrutinee (NbeIdJVar.v's [cper_cjpair]), so the glued
    substitution extends by it ([genv_idJ_pair]), the motive is glued
    there, and the result crosses to the closure of the type's instance
    along the model ([glu_along]). Part (n5d5e4c5b) of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's GluingSumrecNe.v
    ([gsumrec_ne]), whose header gives the sources, and NbeSemIdJNe.v
    ([idJ_stage_ne]) for the model's side. C4 has no identity types.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import GluingIdJMotive GluingTieUnglue GluingGuardSigma GluingReflect
  NbeRbId NbeNeIdJ NbeIdJVar NbeNeSumrec NbeRegularRead Presupposition.

(** A computation reading a neutral at an identity type at the identity
    stage reads it, up to its closure, at that stage moved along the
    identity. *)
Lemma cneut_id_dvar2 c e : creg c -> cneut_id c e ->
  exists m0 A1 a01 a11 rho1 d1, c m0 (dcomp dvar dvar) = RNe (TId A1 a01 a11) rho1 d1 e.
Proof.
  intros (_ & V) (m & A1 & a01 & a11 & r & d & E).
  pose proof (rrel_req _ _ (V m dvar (dcomp dvar dvar) (seq_sym _ _ (dcomp_id_l dvar)))) as Q.
  rewrite E in Q; destruct (req_ne_inv _ _ _ _ _ Q) as (r' & d' & E' & _).
  exists m, A1, a01, a11, r', d'; exact E'.
Qed.

Section IdJNe.
  Variables (phi : list cof) (Gamma : list ty) (A : ty) (a0 a1 : tm) (C : ty) (c s : tm).
  Hypotheses (WA : wf_ty phi Gamma A) (HS : wf_ty phi Gamma (singleton A a1))
    (WC : wf_ty phi (singleton A a1 :: Gamma) C) (Ts : has_ty phi Gamma s (TId A a0 a1))
    (Tc : has_ty phi Gamma c (ty_subst1 (pair a1 (trefl a1)) C)).
  Hypothesis H1 : forall zeta,
    csem_has_ty (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta a1) (ty_dsubst zeta A).
  Hypotheses (IA : gsem_ty phi Gamma A) (I0 : gsem_tm phi Gamma a0 A) (I1 : gsem_tm phi Gamma a1 A)
    (IS : gsem_ty phi Gamma (singleton A a1)) (IC : gsem_ty phi (singleton A a1 :: Gamma) C)
    (IT : gsem_ty phi Gamma (ty_subst1 (pair a1 (trefl a1)) C))
    (Ic : gsem_tm phi Gamma c (ty_subst1 (pair a1 (trefl a1)) C)) (Is : gsem_tm phi Gamma s (TId A a0 a1)).
  Variables (Delta : list ty) (tau : nat -> tm) (rho : cenv) (delta : stage).
  Hypothesis Hg : genv phi Gamma Delta tau rho delta.

  Local Notation A' := (ty_subst tau (ty_dsubst delta A)).
  Local Notation a0' := (tm_subst tau (tm_dsubst delta a0)).
  Local Notation a1' := (tm_subst tau (tm_dsubst delta a1)).
  Local Notation C0 := (ty_subst (up tau) (ty_dsubst delta C)).
  Local Notation c' := (tm_subst tau (tm_dsubst delta c)).
  Local Notation s' := (tm_subst tau (tm_dsubst delta s)).
  Local Notation X := (ceval s rho delta).
  Local Notation rs := (cenv_shift dvar rho).
  Local Notation dS := (dcomp dvar delta).
  Local Notation N := (cne_env (ceval s rho delta) (dcomp dvar dvar)).

  Let Gr : cereg rho := proj1 (proj2 (proj2 (proj2 Hg))).
  Let T0 : has_ty phi Gamma a0 A := proj1 (proj2 (wf_id_inv _ _ _ _ _ (has_ty_wf_ty _ _ _ _ Ts))).
  Let T1 : has_ty phi Gamma a1 A := proj2 (proj2 (wf_id_inv _ _ _ _ _ (has_ty_wf_ty _ _ _ _ Ts))).

  (** The endpoints' type's normal type, read back, the endpoints'
      normal forms, and the identity type's. *)
  Lemma gid_inst_nf : exists NA n0 n1, crbty A rho delta NA /\ nfty_of Delta A' NA /\
    nf_of Delta A' a0' n0 /\ nf_of Delta A' a1' n1 /\ nbety Delta (TId A' a0' a1') (TId NA n0 n1).
  Proof.
    destruct IA as (lA & IA').
    destruct (gty_at _ _ _ _ _ _ Gr (IA' _ _ _ _ Hg)) as (PA & EA & DA & HA).
    destruct (glu_tyof _ _ _ _ _ _ _ DA Gr _ _ HA) as (NA & Ra & Na & _).
    assert (Hb : forall b, has_ty phi Gamma b A -> gsem_tm phi Gamma b A ->
      exists n, crb A rho delta (ceval b rho delta) n /\ nf_of Delta A' (tm_subst tau (tm_dsubst delta b)) n).
    { intros b Tb Ib.
      destruct (gsem_tm_inst _ _ _ _ (ex_intro _ lA IA') Ib _ _ _ _ Hg) as (lb & Gb).
      pose proof (gl_at_type _ _ _ _ _ _ _ _ _ _ Gr (IA' _ _ _ _ Hg) Gb) as Gb2.
      pose proof (genv_tm_cper _ _ _ _ _ _ _ _ Tb Hg) as Pb.
      destruct (cper_crb_self _ _ _ _ Gr Pb) as (n & Hn).
      exists n; split; [exact Hn |].
      exact (gl_reify _ _ _ _ _ _ _ _ _ Gr Gb2 (genv_tm_tie _ _ _ _ _ _ _ _ Tb Hg) Pb Hn). }
    destruct (Hb a0 T0 I0) as (n0 & C0' & N0); destruct (Hb a1 T1 I1) as (n1 & C1 & N1).
    exists NA, n0, n1; split; [exact Ra | split; [exact Na | split; [exact N0 | split; [exact N1 |]]]].
    exact (genv_nbety _ _ _ _ _ _ _ _ (has_ty_wf_ty _ _ _ _ Ts) Hg (crbty_id_of _ _ _ _ _ _ _ _ Gr Ra C0' C1)).
  Qed.

  (** The pair of the identity type's left end and the scrutinee, typed
      and glued at the singleton. *)
  Lemma has_ty_pair_end : has_ty phi Gamma (pair a0 s) (singleton A a1).
  Proof.
    destruct (wf_sigma_inv _ _ _ _ HS) as [_ WF].
    unfold singleton; apply T_pair; [exact WA | exact WF | exact T0 |].
    rewrite singleton_fam_subst; exact Ts.
  Qed.

  Lemma gsem_pair_end : gsem_tm phi Gamma (pair a0 s) (singleton A a1).
  Proof.
    destruct (wf_sigma_inv _ _ _ _ HS) as [_ WF].
    unfold singleton; apply gsem_T_pair; [exact WA | exact WF | exact T0 | | exact IA
      | exact (gsem_singleton_fam _ _ _ _ HS T1 IA I1) | exact I0 |];
      rewrite singleton_fam_subst; assumption.
  Qed.

  (** Where the scrutinee reads a neutral at the identity stage, the pair
      of the neutral's left end and the scrutinee is related to the pair
      of the identity type's left end and the scrutinee, and extends the
      glued substitution. *)
  Lemma genv_idJ_pair m0 A1 a01 a11 rho1 d1 e :
    ceval s rho delta m0 (dcomp dvar dvar) = RNe (TId A1 a01 a11) rho1 d1 e ->
    cper (singleton A a1) rho delta (cjpair (ceval a01 N d1) (comp_shift dvar X)) (ceval (pair a0 s) rho delta) /\
    genv phi (singleton A a1 :: Gamma) Delta (scons (tm_subst tau (tm_dsubst delta (pair a0 s))) tau)
      (ccons (cjpair (ceval a01 N d1) (comp_shift dvar X)) rho) delta.
  Proof.
    intros Eb.
    pose proof Hg as (Hs & _ & _ & _ & Ep & _).
    pose proof (genv_tm_cper _ _ _ _ _ _ _ _ Ts Hg) as Px.
    pose proof (csat_comp _ dvar _ Hs) as Hs1.
    pose proof (cereg_shift dvar _ Gr) as G1.
    pose proof (csem_shift _ _ _ _ _ _ _ dvar (proj1 (csem_ty_eq_of _ _ _ _ (TE_refl _ _ _ WA))) Hs Gr Gr Ep) as E1.
    pose proof (id_end0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ true Gr Px Eb) as P0; cbv iota in P0.
    assert (P0' : cper (ty_subst var A) rs dS (ceval a01 N d1) (ceval (tm_subst var a0) rs dS))
      by (rewrite ty_subst_id, tm_subst_id; exact P0).
    pose proof (cper_r_eq _ _ _ _ _ _ G1 (creg_eval _ _ _ G1) (comp_eq_shift_eval dvar s rho delta Gr)
      (cper_shift _ _ _ _ _ dvar Gr Px)) as Xs.
    assert (Xs' : cper (ty_subst var (TId A a0 a1)) rs dS (comp_shift dvar X) (ceval (tm_subst var s) rs dS))
      by (rewrite ty_subst_id, tm_subst_id; exact Xs).
    pose proof (cper_cjpair _ _ _ _ _ H1 _ _ _ Hs1 G1 E1 _ _ s P0' Xs') as J.
    rewrite ty_subst_id, tm_subst_id in J.
    pose proof (cper_eenv _ _ _ _ _ _ _ G1 Gr (ceenv_shift_dvar _ Gr) (dcomp_id_l delta) J) as J1.
    pose proof (cper_r_eq _ _ _ _ _ _ Gr (creg_eval _ _ _ Gr)
      (comp_eq_eval _ _ _ _ _ (ceenv_shift_dvar _ Gr) (dcomp_id_l delta)) J1) as Jr.
    split; [exact Jr |].
    pose proof (cper_refl _ _ _ _ _ Gr Jr) as Jc.
    destruct (gsem_tm_inst _ _ _ _ IS gsem_pair_end _ _ _ _ Hg) as (lp & Gp).
    destruct (genv_cteq _ _ _ _ _ _ _ _ (TE_refl _ _ _ HS) Hg) as (k & CT).
    assert (Gs : forall sg, exists P E, glu lp (singleton A a1) (cenv_shift sg rho) (dcomp sg delta) P E)
      by (intros sg; destruct (Gp sg) as (P & E & D & _); exists P, E; exact D).
    pose proof (gl_along _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr CT (cper_sym _ _ _ _ _ Gr Jr) Gs Gp) as Gp'.
    pose proof (gtie_along _ _ _ _ _ _ _ _ Gr (genv_ty_rel _ _ _ _ _ _ _ HS Hg) (cper_sym _ _ _ _ _ Gr Jr)
      (genv_tm_tie _ _ _ _ _ _ _ _ has_ty_pair_end Hg)) as Yp.
    exact (genv_cons _ _ _ _ _ _ _ _ _ lp Hg HS Jc Yp Gp').
  Qed.

  (** A scrutinee reading a neutral, related to a neutral form of its
      instance: the [idJ] of the readbacks, reflected. *)
  Theorem gidJ_ne e L P E : cneut_id X e -> ne_of Delta s' e (TId A' a0' a1') ->
    glu L (ty_subst1 (pair a0 s) C) rho delta P E ->
    E Delta (ty_subst1 (pair a0' s') C0) (idJ A' C0 c' s') (ceval (idJ A C c s) rho delta).
  Proof.
    intros Ne Hne D.
    pose proof (creg_eval s _ delta Gr) as RX.
    destruct (cneut_id_dvar2 _ _ RX Ne) as (m0 & A1 & a01 & a11 & rho1 & d1 & Eb).
    (* The readbacks of the endpoints' type, the motive and the base case,
       with their normal forms. *)
    destruct (gidJ_motive _ _ _ _ _ _ _ WA HS WC Ts H1 IS IC _ _ _ _ Hg _ _ _ _ _ _ _ Eb) as (TC & Hm & Nm).
    destruct (gidJ_base _ _ _ _ _ _ _ _ WA WC Ts Tc H1 IT Ic _ _ _ _ Hg _ _ _ _ _ _ _ Eb) as (tc & Hc & Nc).
    destruct gid_inst_nf as (NA & n0 & n1 & Ra & Na & N0 & N1 & Ni).
    pose proof (T_idJ _ _ _ _ _ _ _ _ Ts WA HS WC Tc (has_ty_wf_ty _ _ _ _ Ts)) as Tj.
    pose proof (genv_has_ty _ _ _ _ _ _ Hg _ _ Tj) as Tj'.
    rewrite ty_inst_subst1 in Tj'; cbn [tm_dsubst tm_subst] in Tj'.
    pose proof (no_idJ _ _ _ _ _ _ _ _ _ _ _ _ _ Tj' Hne Na Ni N0 N1 Nm Nc) as Hn.
    (* The [idJ]'s reading. *)
    pose proof (cereg_cne _ (dcomp dvar dvar) RX) as GN.
    pose proof (crbty_ext _ _ _ _ _ _ (ceenv_sym _ _ (ceenv_shift_dvar _ Gr)) (seq_sym _ _ (dcomp_id_l delta)) Ra)
      as Ra'.
    pose proof (rcof_idJ_ne A C c s rho delta dvar A1 a01 a11 _ d1 e NA TC tc Gr GN
      (ex_intro _ m0 (cne_reads _ _ _ _ _ _ _ (proj1 RX) Eb)) Ra' Hm Hc) as Rc.
    (* The motive glued under the pair of the neutral's left end and the
       scrutinee. *)
    destruct (genv_idJ_pair _ _ _ _ _ _ _ Eb) as (Jr & Hg1).
    destruct IC as (lC & ICl).
    pose proof (ICl _ _ _ _ Hg1) as Hu; rewrite <- ty_subst1_up in Hu.
    pose proof (cereg_ccons _ _ (proj1 (cper_reg _ _ _ _ _ Jr)) Gr) as Gc.
    pose proof (cereg_ccons _ _ (proj1 (cper_reg _ _ _ _ _ Jr)) (cereg_shift dvar _ Gr)) as Gs.
    pose proof (ceenv_ccons _ _ _ _ (comp_eq_refl (cjpair (ceval a01 N d1) (comp_shift dvar X))) (ceenv_sym _ _ (ceenv_shift_dvar _ Gr))) as Es.
    pose proof (seq_sym _ _ (dcomp_id_l delta)) as Sd.
    destruct (gty_at _ _ _ _ _ _ Gc Hu) as (P1 & E1 & D1 & Hp1).
    pose proof (genv_tm_cper _ _ _ _ _ _ _ _ Tj Hg) as Pc.
    destruct (genv_family_cper _ _ _ _ _ _ _ _ _ _ WC Hg Jr) as (k & C2).
    pose proof (proj1 (cper_teq _ _ _ _ _ _ _ _ _ Gr Gc (cteq_sym _ _ _ _ _ _ _ Gc Gr C2)) Pc) as Pc1.
    pose proof (glu_reflect _ _ _ _ _ _ _ _ _ _ _ (glu_ext _ _ _ _ _ _ _ _ Gc Gs Es Sd D1) Gs Hp1 Hn
      (cper_eenv _ _ _ _ _ _ _ Gc Gs Es Sd Pc1) Rc) as Hr.
    exact (glu_along _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gc Gr C2 Pc D1 D Hr).
  Qed.
End IdJNe.
