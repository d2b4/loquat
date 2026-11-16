(** The rule of [natrec] in C5's semantic judgments (GluingSemantic.v),
    under a glued substitution, at a scrutinee that reads at the identity
    stage a normal form neither zero nor a successor: that normal form
    is neutral, and the [natrec] is glued as a neutral [if] is
    (GluingIf.v), the reflection of the [natrec] of its readbacks, the
    motive's being the normal type its clause holds, the base's its
    reification at zero and the step's its reification under the
    predecessor's variable and the recursive call (GluingNatrecStep.v);
    reflection stands at the motive's closure under the scrutinee, and
    the result crosses to the closure of the type's instance along the
    model ([glu_along]). A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's GluingIf.v ([gif_scrut],
    [gif_branch], [gif_ne]) and GluingBoolParts.v ([nf_of_bool_ne]),
    whose headers give the sources. C4 has no natural numbers.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianTarget Require Import GluingNatrecStep GluingNatVar GluingBranch GluingBaseRules
  GluingReflect NbeNeNatrec NbeSemNatrecNe NbeNeIf NbeDistinct NfOfInv.
Import ListNotations.

(** A normal form at [nat] other than zero or a successor is neutral. *)
Lemma nf_of_nat_ne Gamma u e : nf_of Gamma TNat u e -> e <> tzero -> (forall t, e <> tsucc t) ->
  ne_of Gamma u e TNat.
Proof.
  intros H Hz Hs; destruct (nf_of_inv _ _ _ _ H) as (w0 & A0 & Hr & E & EA).
  destruct e; cbn in Hr; try contradiction;
    try match goal with Hr : match ?T with _ => _ end |- _ => destruct T; cbn in Hr end;
    try (destruct Hr as [_ Hr]; exact (no_conv _ _ _ _ _ _ Hr E EA));
    repeat match goal with Hr : exists _, _ |- _ => destruct Hr as [? Hr] end;
    repeat match goal with Hr : _ /\ _ |- _ => destruct Hr as [? Hr] end; subst;
    try congruence; try (exfalso; eapply Hs; reflexivity);
    try (exfalso; discriminate (ty_eq_former _ _ _ _ _ EA eq_refl eq_refl)).
  all: try (exact (no_conv _ _ _ _ _ _ Hr E EA)).
  all: try match goal with He : nfglue_of _ _ _ _ _ _ _ _ _ |- _ =>
    inversion He; subst; exfalso; eapply (ty_eq_glue_former _ _ _ _ _ TNat _ eq_refl); eauto end.
Qed.

(** Cofinal computations read cofinally at each stage. *)
Lemma rcof_ccof c d sigma : ccof c d -> rcof (fun m => c m sigma) (fun m => d m sigma).
Proof.
  intros (L1 & L2); split; intros m.
  - destruct (L1 m) as (m' & H); exists m'; exact (H sigma).
  - destruct (L2 m) as (m' & H); exists m'; exact (H sigma).
Qed.

Section NatrecNe.
  Variables (phi : list cof) (Gamma : list ty) (C : ty) (z s x : tm).
  Hypotheses (HC : wf_ty phi (TNat :: Gamma) C) (Tz : has_ty phi Gamma z (ty_subst1 tzero C))
    (Ts : has_ty phi (C :: TNat :: Gamma) s (natrec_step_ty C)) (Tx : has_ty phi Gamma x TNat)
    (IC : gsem_ty phi (TNat :: Gamma) C) (Iz : gsem_tm phi Gamma z (ty_subst1 tzero C))
    (Is : gsem_tm phi (C :: TNat :: Gamma) s (natrec_step_ty C)) (Ix : gsem_tm phi Gamma x TNat).
  Variables (Delta : list ty) (tau : nat -> tm) (rho : cenv) (delta : stage).
  Hypothesis Hg : genv phi Gamma Delta tau rho delta.

  Local Notation C0 := (ty_subst (up tau) (ty_dsubst delta C)).
  Local Notation z' := (tm_subst tau (tm_dsubst delta z)).
  Local Notation s' := (tm_subst (up (up tau)) (tm_dsubst delta s)).
  Local Notation x' := (tm_subst tau (tm_dsubst delta x)).
  Local Notation X := (ceval x rho delta).
  Local Notation c := (ceval (natrec C z s x) rho delta).

  Let Gr : cereg rho := proj1 (proj2 (proj2 (proj2 Hg))).
  Let HG : wf_ctx phi Gamma := proj1 (proj2 Hg).
  Let RX : creg X := creg_eval x _ delta Gr.
  Let Px : cper TNat rho delta X X := genv_tm_cper _ _ _ _ _ _ _ _ Tx Hg.

  (** The scrutinee is related to what it reads. *)
  Lemma gnatrec_scrut t : cnf X dvar t -> nf_of Delta TNat x' t.
  Proof.
    intros (m & Ht).
    destruct (gsem_tm_inst _ _ _ _ (gsem_W_nat _ _) Ix _ _ _ _ Hg) as (l & Gu).
    refine (gl_reify _ _ _ _ _ _ _ _ _ Gr Gu (genv_tm_tie _ _ _ _ _ _ _ _ Tx Hg) Px _).
    exists (S m); exact (Ht (S m) (Nat.le_succ_diag_r m)).
  Qed.

  (** The base, at the closure a neutral [natrec] reads it in: its
      readback, and the normal form it is related to. *)
  Lemma gnatrec_base : exists tz,
    crb C (ccons (fun _ => vzero) (cenv_shift dvar rho)) (dcomp dvar delta)
      (comp_shift dvar (ceval z rho delta)) tz /\ nf_of Delta (ty_subst1 tzero C0) z' tz.
  Proof.
    pose proof (cper_nat_rnf tzero rho delta Gr) as P0.
    refine (gl_branch_const _ _ _ _ _ _ _ _ _ _ (W_nat _ _ HG) HC (T_zero _ _ HG) Tz (gsem_W_nat _ _) IC
      (gsem_T_zero _ _) Iz Hg eq_refl _).
    exact (cper_r_ccof _ _ _ _ _ _ Gr (creg_eval _ _ _ Gr) (ccof_eval_zero _ _) P0).
  Qed.

  (** A neutral scrutinee: the [natrec] of the readbacks, reflected. *)
  Lemma gnatrec_ne e L P E : e <> tzero -> (forall t, e <> tsucc t) -> cnf X dvar e ->
    glu L (ty_subst1 x C) rho delta P E ->
    E Delta (ty_subst1 x' C0) (natrec C0 z' s' x') c.
  Proof.
    intros Hz Hs Ct D.
    destruct (proj1 (cper_nat_iff _ _ _ _ Gr) Px) as (_ & _ & NX & _ & _).
    pose proof (cnf_rnf _ _ _ RX (proj1 NX) Ct) as Hb.
    pose proof (nf_of_nat_ne _ _ _ (gnatrec_scrut e Ct) Hz Hs) as Hne.
    destruct IC as (lC & ICl).
    (* The motive's normal type. *)
    pose proof (ICl _ _ _ _ (genv_motive_nat _ _ _ _ _ _ Hg)) as Hm.
    rewrite ty_motive_eq in Hm.
    pose proof (cereg_ccons _ _ (proj1 (cper_reg _ _ _ _ _ (cper_nat_rnf (var 0) _ delta Gr)))
      (cereg_ren S _ (cereg_shift dvar _ Gr))) as Gm.
    destruct (gty_at _ _ _ _ _ _ Gm Hm) as (Pm & Em & Dm & Hpm).
    destruct (glu_tyof _ _ _ _ _ _ _ Dm Gm _ _ Hpm) as (TC & Rm & Nm & _).
    (* The base's and the step's normal forms, and the [natrec]'s reading. *)
    destruct gnatrec_base as (tz & H1 & N1).
    destruct (gl_natrec_step _ _ _ _ HC Ts (ex_intro _ lC ICl) Is _ _ _ _ Hg) as (ts & H2 & N2).
    pose proof (no_natrec _ _ _ _ _ _ _ _ _ Nm Hne N1 N2) as Hn.
    pose proof (rcof_trans _ _ _ (rcof_ccof _ _ dvar (ccof_natrec C z s x rho delta Gr))
      (rcof_cnatrec_ne C s rho delta dvar (ceval z rho delta) X e TC tz ts Gr
        (proj1 (creg_eval z _ delta Gr)) RX Hb Hz Hs Rm H1 H2)) as Rc.
    (* Reflection, at the motive's closure under the scrutinee. *)
    destruct (gsem_tm_inst _ _ _ _ (gsem_W_nat _ _) Ix _ _ _ _ Hg) as (lu & Gu).
    pose proof (ICl _ _ _ _ (genv_cons _ _ _ _ _ _ _ _ _ _ Hg (W_nat _ _ HG) Px
      (genv_tm_tie _ _ _ _ _ _ _ _ Tx Hg) Gu)) as Hu.
    rewrite <- ty_subst1_up in Hu.
    pose proof (cereg_ccons _ _ RX Gr) as Gc.
    destruct (gty_at _ _ _ _ _ _ Gc Hu) as (P1 & E1 & D1 & Hp1).
    pose proof (cereg_ccons _ _ (creg_shift dvar _ RX) (cereg_shift dvar _ Gr)) as Gs.
    pose proof (ceenv_ccons _ _ _ _ (comp_eq_sym _ _ (comp_eq_shift_dvar _ RX))
      (ceenv_sym _ _ (ceenv_shift_dvar _ Gr))) as Es.
    pose proof (seq_sym _ _ (dcomp_id_l delta)) as Sd.
    pose proof (genv_tm_cper _ _ _ _ _ _ _ _ (T_natrec _ _ _ _ _ _ HC Tz Ts Tx) Hg) as Pc.
    destruct (genv_family_at _ _ _ _ _ _ _ _ _ HC Tx Hg) as (k & C2).
    pose proof (proj1 (cper_teq _ _ _ _ _ _ _ _ _ Gr Gc (cteq_sym _ _ _ _ _ _ _ Gc Gr C2)) Pc) as Pc1.
    pose proof (glu_reflect _ _ _ _ _ _ _ _ _ _ _ (glu_ext _ _ _ _ _ _ _ _ Gc Gs Es Sd D1) Gs Hp1 Hn
      (cper_eenv _ _ _ _ _ _ _ Gc Gs Es Sd Pc1) Rc) as Hr.
    exact (glu_along _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gc Gr C2 Pc D1 D Hr).
  Qed.
End NatrecNe.

(** * Examples *)

(** A variable at [nat], read as itself, is neutral. *)
Example nf_of_nat_ne_var : ne_of [TNat] (var 0) (var 0) TNat.
Proof.
  pose proof (C_cons _ _ _ (C_nil []) (W_nat _ _ (C_nil []))) as Hc.
  pose proof (T_var _ _ _ _ Hc (in_here [] TNat)) as Hv.
  exact (nf_of_nat_ne _ _ _ (nf_ne_nat _ _ _ (no_var _ _ _ Hv)) ltac:(discriminate)
    (fun t => ltac:(discriminate))).
Qed.
