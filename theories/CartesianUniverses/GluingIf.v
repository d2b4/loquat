(** The rule of [if] in C4's semantic judgments (GluingSemantic.v), at every
    motive. The scrutinee reads, at the identity stage, a normal form it is
    related to. At [true] or [false] the [if] is glued to the branch's computation,
    by its computation rule in the terms and in the model. At any other normal
    form, which is then neutral, it is the reflection of the [if] of its readbacks,
    the motive's being the normal type its clause holds and the branches' their
    reifications; reflection stands at the motive's closure under the scrutinee,
    and the result crosses to the closure of the type's instance along the model
    ([glu_along]). Part (n4d7a) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingIf.v (CartesianCircle). Departures:
    computations stand where C3 reads a value at each fuel, so that no case at
    fuel [0] arises, and the type's instance is glued by its own judgment
    ([gsem_ty_subst1]).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingBoolParts,
    CartesianUniverses.GluingReflect, CartesianUniverses.GluingReflectEl,
    CartesianUniverses.GluingReflectPath,
    CartesianUniverses.NbeNeIfStuck, CartesianUniverses.Functionality,
    CartesianUniverses.SyntaxLaws, CartesianUniverses.GluingParts,
    CartesianUniverses.NbeSemDsubst, CartesianUniverses.NbeSubst,
    CartesianUniverses.NbeShiftLaws, CartesianUniverses.NbeSubstWk,
    CartesianUniverses.ContextLaws,
    CartesianUniverses.Presupposition, CartesianUniverses.Inversion, Stdlib.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianUniverses Require Export GluingBoolParts.
From Loquat.CartesianUniverses Require Import ContextLaws Functionality GluingParts GluingReflect
  GluingReflectEl GluingReflectPath Inversion NbeNeIfStuck NbeSemDsubst NbeShiftLaws NbeSubst NbeSubstWk
  Presupposition SyntaxLaws.
Import ListNotations.

(** * The cases *)

Section If.
  Variables (phi : list cof) (Gamma : list ty) (C : ty) (u v1 v2 : tm).
  Hypotheses (HC : wf_ty phi (TBool :: Gamma) C) (Tu : has_ty phi Gamma u TBool)
    (T1 : has_ty phi Gamma v1 (ty_subst1 ttrue C)) (T2 : has_ty phi Gamma v2 (ty_subst1 tfalse C))
    (IC : gsem_ty phi (TBool :: Gamma) C) (Iu : gsem_tm phi Gamma u TBool)
    (I1 : gsem_tm phi Gamma v1 (ty_subst1 ttrue C)) (I2 : gsem_tm phi Gamma v2 (ty_subst1 tfalse C)).
  Variables (Delta : list ty) (tau : nat -> tm) (rho : cenv) (delta : stage).
  Hypothesis Hg : genv phi Gamma Delta tau rho delta.

  Local Notation C0 := (ty_subst (up tau) (ty_dsubst delta C)).
  Local Notation u' := (tm_subst tau (tm_dsubst delta u)).
  Local Notation v1' := (tm_subst tau (tm_dsubst delta v1)).
  Local Notation v2' := (tm_subst tau (tm_dsubst delta v2)).
  Local Notation b := (ceval u rho delta).
  Local Notation c := (ceval (tif C u v1 v2) rho delta).

  Let Gr : cereg rho := proj1 (proj2 (proj2 (proj2 Hg))).
  Let HD : wf_ctx [] Delta := proj1 (proj2 (proj2 Hg)).
  Let HG : wf_ctx phi Gamma := proj1 (proj2 Hg).
  Let Rb : creg b := creg_eval u _ delta Gr.
  Let Pb : cper TBool rho delta b b := genv_tm_cper _ _ _ _ _ _ _ _ Tu Hg.

  (** The motive's instance under its binder. *)
  Lemma gif_motive_eq : ty_subst (scons (var 0) (fun n => tm_ren S (tm_dsubst dvar (tau n))))
    (ty_dsubst (dcomp dvar delta) C) = C0.
  Proof.
    assert (E : ty_dsubst (dcomp dvar delta) C = ty_dsubst delta C).
    { transitivity (ty_dsubst dvar (ty_dsubst delta C)); [rewrite ty_dsubst_comp; reflexivity | apply ty_dsubst_id]. }
    rewrite E; apply ty_subst_ext; intros [| n]; [reflexivity |]; cbn; rewrite tm_dsubst_id; reflexivity.
  Qed.

  Lemma gif_wf : wf_ty [] (TBool :: Delta) C0.
  Proof.
    pose proof (genv_wf_ty _ _ _ _ _ _ (genv_motive _ _ _ _ _ _ Hg) _ HC) as H.
    rewrite gif_motive_eq in H; exact H.
  Qed.

  (** The scrutinee is related to what it reads. *)
  Lemma gif_scrut t : cnf b dvar t -> nf_of Delta TBool u' t.
  Proof.
    intros (m & Ht).
    destruct (gsem_tm_inst _ _ _ _ (gsem_W_bool _ _) Iu _ _ _ _ Hg) as (l & Gu).
    refine (gl_reify _ _ _ _ _ _ _ _ _ Gr Gu (genv_tm_tie _ _ _ _ _ _ _ _ Tu Hg) Pb _).
    exists (S m); exact (Ht (S m) (Nat.le_succ_diag_r m)).
  Qed.

  (** A constant scrutinee: the [if] is glued as its branch. *)
  Lemma gif_const t v L P E : t = ttrue /\ v = v1 \/ t = tfalse /\ v = v2 -> cnf b dvar t ->
    glu L (ty_subst1 u C) rho delta P E ->
    E Delta (ty_subst1 u' C0) (tif C0 u' v1' v2') c.
  Proof.
    intros Hsel Ct D.
    assert (Ht : t = ttrue \/ t = tfalse) by (destruct Hsel as [(-> & _) | (-> & _)]; [now left | now right]).
    assert (Tv : has_ty phi Gamma v (ty_subst1 t C)) by (destruct Hsel as [(-> & ->) | (-> & ->)]; assumption).
    assert (Iv : gsem_tm phi Gamma v (ty_subst1 t C)) by (destruct Hsel as [(-> & ->) | (-> & ->)]; assumption).
    assert (Tt : has_ty phi Gamma t TBool) by (destruct Ht as [-> | ->]; [apply T_true | apply T_false]; exact HG).
    assert (It : gsem_tm phi Gamma t TBool) by (destruct Ht as [-> | ->]; [apply gsem_T_true | apply gsem_T_false]).
    assert (Et : tm_subst tau (tm_dsubst delta t) = t) by (destruct Ht as [-> | ->]; reflexivity).
    pose proof (gsem_ty_subst1 _ _ _ _ _ (W_bool _ _ HG) HC Tt (gsem_W_bool _ _) IC It) as IT.
    destruct (gsem_tm_inst _ _ _ _ IT Iv _ _ _ _ Hg) as (l & Gv).
    (* In the model, the motive at the scrutinee is the motive at the constant. *)
    destruct (proj1 (cper_bool_iff _ _ _ _ Gr) Pb) as (_ & _ & Bb & _ & _).
    assert (Hall : forall s, cnf b s t).
    { intros s; exact (cnf_seq _ _ _ _ Rb (dcomp_id_r s) (proj2 Bb dvar s t Ht Ct)). }
    pose proof (cper_bool_const b t rho delta Ht Gr Rb (proj1 Bb) Hall) as Hx.
    destruct (genv_family_lvl _ _ _ _ HC) as (k & Hk).
    pose proof (cereg_ccons _ _ Rb Gr) as Gc.
    pose proof (cteq_trans _ _ _ _ _ _ _ _ _ _ Gr Gc Gr (cteq_sym _ _ _ _ _ _ _ Gc Gr (Hk _ _ _ _ t _ Hg Hx))
      (Hk _ _ _ _ u _ Hg Pb)) as C3.
    pose proof (proj1 (cper_teq _ _ _ _ _ _ _ _ _ Gr Gr C3) (genv_tm_cper _ _ _ _ _ _ _ _ Tv Hg)) as Pv.
    pose proof (cper_if_branch _ _ _ C u v1 v2 rho delta t v Gr Gr Hsel Hall Pv) as Pc.
    pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr C3 (cper_sym _ _ _ _ _ Gr Pc) Gv) as G.
    (* In the terms, the [if] is its branch. *)
    rewrite ty_inst_subst1, Et in G.
    pose proof (nf_of_canon _ _ _ Ht (gif_scrut t Ct)) as Eu.
    pose proof (ty_eq_subst1_arg _ _ _ _ _ _ HD gif_wf (proj1 (tm_eq_has_ty _ _ _ _ _ Eu)) Eu) as Ty.
    pose proof (genv_has_ty _ _ _ _ _ _ Hg _ _ T1) as Hv1.
    pose proof (genv_has_ty _ _ _ _ _ _ Hg _ _ T2) as Hv2.
    rewrite ty_inst_subst1 in Hv1, Hv2; cbn [tm_dsubst tm_subst] in Hv1, Hv2.
    assert (Ered : tm_eq [] Delta (tif C0 t v1' v2') (tm_subst tau (tm_dsubst delta v)) (ty_subst1 t C0)).
    { destruct Hsel as [(-> & ->) | (-> & ->)].
      - apply E_if_true, T_if; [exact gif_wf | apply T_true, HD | exact Hv1 | exact Hv2].
      - apply E_if_false, T_if; [exact gif_wf | apply T_false, HD | exact Hv1 | exact Hv2]. }
    assert (Eif : tm_eq [] Delta (tif C0 u' v1' v2') (tif C0 t v1' v2') (ty_subst1 u' C0))
      by exact (E_if _ _ _ _ _ _ _ _ _ _ (TE_refl _ _ _ gif_wf) Eu (Typing.E_refl _ _ _ _ Hv1) (Typing.E_refl _ _ _ _ Hv2)).
    pose proof (E_trans _ _ _ _ _ _ (E_conv _ _ _ _ _ _ Eif Ty) Ered) as Es.
    pose proof (gl_conv _ _ _ _ _ _ _ _ _ _ Gr G (TE_sym _ _ _ _ Ty) (E_sym _ _ _ _ _ Es)) as G'.
    exact (gl_self _ _ _ _ _ _ _ _ _ _ _ Gr (creg_eval _ _ _ Gr) D G').
  Qed.

  (** A branch at a constant, at the closure a neutral [if] reads it in: its
      readback, and the normal form it is related to. *)
  Lemma gif_branch t v : t = ttrue /\ v = v1 \/ t = tfalse /\ v = v2 ->
    exists n, crb C (ccons (fun _ _ => RNf t) (cenv_shift dvar rho)) (dcomp dvar delta)
        (comp_shift dvar (ceval v rho delta)) n /\
      nf_of Delta (ty_subst1 t C0) (tm_subst tau (tm_dsubst delta v)) n.
  Proof.
    intros Hsel.
    assert (Ht : t = ttrue \/ t = tfalse) by (destruct Hsel as [(-> & _) | (-> & _)]; [now left | now right]).
    assert (Tv : has_ty phi Gamma v (ty_subst1 t C)) by (destruct Hsel as [(-> & ->) | (-> & ->)]; assumption).
    assert (Iv : gsem_tm phi Gamma v (ty_subst1 t C)) by (destruct Hsel as [(-> & ->) | (-> & ->)]; assumption).
    assert (Tt : has_ty phi Gamma t TBool) by (destruct Ht as [-> | ->]; [apply T_true | apply T_false]; exact HG).
    assert (It : gsem_tm phi Gamma t TBool) by (destruct Ht as [-> | ->]; [apply gsem_T_true | apply gsem_T_false]).
    assert (Et : tm_subst tau (tm_dsubst delta t) = t) by (destruct Ht as [-> | ->]; reflexivity).
    pose proof (gsem_ty_subst1 _ _ _ _ _ (W_bool _ _ HG) HC Tt (gsem_W_bool _ _) IC It) as IT.
    destruct (gsem_tm_inst _ _ _ _ IT Iv _ _ _ _ Hg) as (l & Gv).
    pose proof (cper_rnf t rho delta Gr) as Hxx.
    destruct (cper_reg _ _ _ _ _ Hxx) as (Rx & _).
    pose proof (cereg_ccons _ _ Rx Gr) as Gx.
    assert (Hx : cper TBool rho delta (fun _ _ => RNf t) (ceval t rho delta)).
    { apply cper_bool_const; [exact Ht | exact Gr | exact Rx | intros m s; right; exists t; reflexivity |].
      intros s; exists 0; intros m _; reflexivity. }
    destruct (genv_family_cper _ _ _ _ _ _ _ _ _ _ HC Hg Hx) as (k & C1).
    pose proof (cteq_sym _ _ _ _ _ _ _ Gx Gr C1) as C2.
    pose proof (creg_eval v _ delta Gr) as Rv.
    pose proof (proj1 (cper_teq _ _ _ _ _ _ _ _ _ Gr Gx C2) (genv_tm_cper _ _ _ _ _ _ _ _ Tv Hg)) as Pv.
    pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gx C2 Pv Gv) as G.
    (* At the closure shifted to the identity stage. *)
    pose proof (cereg_shift dvar _ Gr) as Gs.
    pose proof (cereg_ccons _ _ Rx Gs) as Gx'.
    pose proof (ceenv_ccons _ _ _ _ (comp_eq_refl (fun _ _ => RNf t)) (ceenv_sym _ _ (ceenv_shift_dvar _ Gr))) as Ee.
    pose proof (seq_sym _ _ (dcomp_id_l delta)) as Sd.
    pose proof (comp_eq_sym _ _ (comp_eq_shift_dvar _ Rv)) as Ev.
    pose proof (creg_shift dvar _ Rv) as Rv'.
    pose proof (gl_ext _ _ _ _ _ _ _ _ _ _ _ Gx Gx' Ee Sd Rv' Ev G) as G'.
    pose proof (cper_ext _ _ _ _ _ _ _ Gx' Ev Ev Rv' Rv' (cper_eenv _ _ _ _ _ _ _ Gx Gx' Ee Sd Pv)) as Pv'.
    destruct (cper_crb_self _ _ _ _ Gx' Pv') as (n & Hn).
    exists n; split; [exact Hn |].
    pose proof (gtie_ext _ _ _ _ _ Rv' Ev (genv_tm_tie _ _ _ _ _ _ _ _ Tv Hg)) as Hy.
    pose proof (gl_reify _ _ _ _ _ _ _ _ _ Gx' G' Hy Pv' Hn) as Nn.
    rewrite ty_inst_subst1, Et in Nn; exact Nn.
  Qed.

  (** A neutral scrutinee: the [if] of the readbacks, reflected. *)
  Lemma gif_ne e L P E : ~ (e = ttrue \/ e = tfalse) -> cnf b dvar e ->
    glu L (ty_subst1 u C) rho delta P E ->
    E Delta (ty_subst1 u' C0) (tif C0 u' v1' v2') c.
  Proof.
    intros He Ct D.
    destruct (proj1 (cper_bool_iff _ _ _ _ Gr) Pb) as (_ & _ & Bb & _ & _).
    pose proof (cnf_rnf _ _ _ Rb (proj1 Bb) Ct) as Hb.
    pose proof (nf_of_bool_ne _ _ _ (gif_scrut e Ct) (fun H => He (or_introl H)) (fun H => He (or_intror H))) as Hne.
    destruct IC as (lC & ICl).
    (* The motive's normal type. *)
    pose proof (ICl _ _ _ _ (genv_motive _ _ _ _ _ _ Hg)) as Hm.
    rewrite gif_motive_eq in Hm.
    pose proof (cereg_ccons _ _ (proj1 (cper_reg _ _ _ _ _ (cper_rnf (var 0) _ delta Gr)))
      (cereg_ren S _ (cereg_shift dvar _ Gr))) as Gm.
    destruct (gty_at _ _ _ _ _ _ Gm Hm) as (Pm & Em & Dm & Hpm).
    destruct (glu_tyof _ _ _ _ _ _ _ Dm Gm _ _ Hpm) as (TC & Rm & Nm & _).
    (* The branches' normal forms, and the [if]'s reading. *)
    destruct (gif_branch ttrue v1 (or_introl (conj eq_refl eq_refl))) as (t1 & H1 & N1).
    destruct (gif_branch tfalse v2 (or_intror (conj eq_refl eq_refl))) as (t2 & H2 & N2).
    pose proof (no_if _ _ _ _ _ _ _ _ _ Nm Hne N1 N2) as Hn.
    pose proof (rcof_if_ne C u v1 v2 rho delta dvar e TC t1 t2 Gr He Hb Rm H1 H2) as Rc.
    (* Reflection, at the motive's closure under the scrutinee. *)
    destruct (gsem_tm_inst _ _ _ _ (gsem_W_bool _ _) Iu _ _ _ _ Hg) as (lu & Gu).
    pose proof (ICl _ _ _ _ (genv_cons _ _ _ _ _ _ _ _ _ _ Hg (W_bool _ _ HG) Pb
      (genv_tm_tie _ _ _ _ _ _ _ _ Tu Hg) Gu)) as Hu.
    rewrite <- ty_subst1_up in Hu.
    pose proof (cereg_ccons _ _ Rb Gr) as Gc.
    destruct (gty_at _ _ _ _ _ _ Gc Hu) as (P1 & E1 & D1 & Hp1).
    pose proof (cereg_ccons _ _ (creg_shift dvar _ Rb) (cereg_shift dvar _ Gr)) as Gs.
    pose proof (ceenv_ccons _ _ _ _ (comp_eq_sym _ _ (comp_eq_shift_dvar _ Rb))
      (ceenv_sym _ _ (ceenv_shift_dvar _ Gr))) as Es.
    pose proof (seq_sym _ _ (dcomp_id_l delta)) as Sd.
    pose proof (genv_tm_cper _ _ _ _ _ _ _ _ (T_if _ _ _ _ _ _ HC Tu T1 T2) Hg) as Pc.
    destruct (genv_family_at _ _ _ _ _ _ _ _ _ HC Tu Hg) as (k & C2).
    pose proof (proj1 (cper_teq _ _ _ _ _ _ _ _ _ Gr Gc (cteq_sym _ _ _ _ _ _ _ Gc Gr C2)) Pc) as Pc1.
    pose proof (glu_reflect _ _ _ _ _ _ _ _ _ _ _ (glu_ext _ _ _ _ _ _ _ _ Gc Gs Es Sd D1) Gs Hp1 Hn
      (cper_eenv _ _ _ _ _ _ _ Gc Gs Es Sd Pc1) Rc) as Hr.
    exact (glu_along _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gc Gr C2 Pc D1 D Hr).
  Qed.
End If.

Theorem gsem_T_if phi Gamma C u v1 v2 : wf_ty phi (TBool :: Gamma) C -> has_ty phi Gamma u TBool ->
  has_ty phi Gamma v1 (ty_subst1 ttrue C) -> has_ty phi Gamma v2 (ty_subst1 tfalse C) ->
  gsem_ty phi (TBool :: Gamma) C -> gsem_tm phi Gamma u TBool ->
  gsem_tm phi Gamma v1 (ty_subst1 ttrue C) -> gsem_tm phi Gamma v2 (ty_subst1 tfalse C) ->
  gsem_tm phi Gamma (tif C u v1 v2) (ty_subst1 u C).
Proof.
  intros HC Tu T1 T2 IC Iu I1 I2.
  pose proof (has_ty_wf_ctx _ _ _ _ Tu) as HG.
  destruct (gsem_ty_subst1 _ _ _ _ _ (W_bool _ _ HG) HC Tu (gsem_W_bool _ _) IC Iu) as (L & HL).
  apply (gsem_tm_intro _ _ _ _ L); intros Delta tau rho delta Hg.
  pose proof Hg as (_ & _ & _ & Gr & _).
  destruct (gty_at _ _ _ _ _ _ Gr (HL _ _ _ _ Hg)) as (P & E & D & _).
  exists P, E; split; [exact D |].
  rewrite ty_inst_subst1; cbn [tm_dsubst tm_subst].
  destruct (proj1 (cper_bool_iff _ _ _ _ Gr) (genv_tm_cper _ _ _ _ _ _ _ _ Tu Hg)) as (_ & _ & _ & _ & Hs).
  destruct (Hs dvar) as (t & Ct & _).
  assert (Dt : t = ttrue \/ t = tfalse \/ ~ (t = ttrue \/ t = tfalse))
    by (destruct t; first [left; reflexivity | right; left; reflexivity | right; right; intros [H | H]; discriminate]).
  destruct Dt as [-> | [-> | Dt]].
  - exact (gif_const _ _ _ _ _ _ HC Tu T1 T2 IC Iu I1 I2 _ _ _ _ Hg _ _ _ _ _ (or_introl (conj eq_refl eq_refl)) Ct D).
  - exact (gif_const _ _ _ _ _ _ HC Tu T1 T2 IC Iu I1 I2 _ _ _ _ Hg _ _ _ _ _ (or_intror (conj eq_refl eq_refl)) Ct D).
  - exact (gif_ne _ _ _ _ _ _ HC Tu T1 T2 IC Iu I1 I2 _ _ _ _ Hg _ _ _ _ Dt Ct D).
Qed.

(** * Examples *)

(** [if true then false else true] is glued in the empty context. *)
Example gsem_if_true : gsem_tm [] [] (tif TBool ttrue tfalse ttrue) TBool.
Proof.
  pose proof (C_nil []) as Hc.
  exact (gsem_T_if [] [] TBool ttrue tfalse ttrue (W_bool _ _ (C_cons _ _ _ Hc (W_bool _ _ Hc)))
    (T_true _ _ Hc) (T_false _ _ Hc) (T_true _ _ Hc) (gsem_W_bool _ _) (gsem_T_true _ _)
    (gsem_T_false _ _) (gsem_T_true _ _)).
Qed.
