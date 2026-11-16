(** The rule of the empty type's eliminator in C5's semantic judgments
    (GluingSemantic.v). At the empty type every normal form is neutral, so
    [emptyrec] is glued as a neutral [if] is (GluingIf.v): the reflection
    of the [emptyrec] of its readbacks, at the motive's closure under the
    scrutinee, crossed to the type's instance along the model. Part
    (n5d5e1) of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's GluingIf.v ([gif_ne]) and
    GluingBoolParts.v ([nf_of_bool_ne], [genv_motive]), whose headers give
    the sources.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianTarget Require Import GluingBranch GluingBaseRules GluingReflect
  NbeSemEmptyrec NbeDistinct NfOfInv NbeNeIf Presupposition.
Import ListNotations.

(** * The empty type's eliminator *)

(** A normal form at the empty type is neutral. *)
Lemma nf_of_empty_ne Gamma u e : nf_of Gamma TEmpty u e -> ne_of Gamma u e TEmpty.
Proof.
  intros H; destruct (nf_of_inv _ _ _ _ H) as (w0 & A0 & Hr & E & EA).
  destruct e; cbn in Hr; try contradiction;
    try match goal with Hr : match ?T with _ => _ end |- _ => destruct T; cbn in Hr end;
    try (destruct Hr as [_ Hr]; exact (no_conv _ _ _ _ _ _ Hr E EA));
    repeat match goal with Hr : exists _, _ |- _ => destruct Hr as [? Hr] end;
    repeat match goal with Hr : _ /\ _ |- _ => destruct Hr as [? Hr] end; subst;
    try congruence;
    try (exfalso; discriminate (ty_eq_former _ _ _ _ _ EA eq_refl eq_refl)).
  all: try (exact (no_conv _ _ _ _ _ _ Hr E EA)).
  all: try match goal with He : nfglue_of _ _ _ _ _ _ _ _ _ |- _ =>
    inversion He; subst; exfalso; eapply (ty_eq_glue_former _ _ _ _ _ TEmpty _ eq_refl); eauto end.
Qed.

(** Under the binder of [emptyrec]'s motive. *)
Lemma cper_vvar0_empty rho delta : cereg rho -> cper TEmpty rho delta (fun _ => vvar0) (fun _ => vvar0).
Proof.
  intros G; apply (cper_empty_iff _ _ _ _ G).
  assert (R : creg (fun _ => vvar0))
    by (split; [intros m m' _ sigma; apply rle_refl | intros m; apply (vrel_nf (var 0))]).
  assert (B : forall (m : nat) sigma, rnfs (vvar0 sigma)) by (intros m sigma; right; eexists; reflexivity).
  split; [exact R | split; [exact R | split; [exact B | split; [exact B |]]]].
  intros sigma; exists (var 0); split; exists 0; intros m _; reflexivity.
Qed.

Lemma gl_var0_empty l rho delta Delta : cereg rho -> wf_ctx [] (TEmpty :: Delta) ->
  gl l TEmpty rho delta (TEmpty :: Delta) TEmpty (var 0) (fun _ => vvar0).
Proof.
  intros Gr Wc s.
  eexists; eexists; split; [apply glu_empty; [apply gty_same_refl | apply gtm_same_refl] |].
  assert (Hv : has_ty [] (dctx s (TEmpty :: Delta)) (var 0) TEmpty).
  { exact (T_var _ _ _ _ (wf_ctx_dsubst s _ Wc) (in_ctx_dsubst s _ _ _ (in_here _ _))). }
  split.
  - refine (Logic.conj (proj1 (cper_reg _ _ _ _ _ (cper_vvar0_empty rho delta Gr))) (Logic.conj Hv _)).
    exact (tyof_empty_self _ _ _ (wf_ctx_dsubst s _ Wc)).
  - intros m; split; [exact I |]; intros t Ht; injection Ht as <-.
    apply nf_ne_empty, no_var, Hv.
Qed.

Lemma genv_motive_empty phi Gamma Delta tau rho delta : genv phi Gamma Delta tau rho delta ->
  genv phi (TEmpty :: Gamma) (TEmpty :: Delta) (scons (var 0) (fun n => tm_ren S (tm_dsubst dvar (tau n))))
    (ccons (fun _ => vvar0) (cenv_ren S (cenv_shift dvar rho))) (dcomp dvar delta).
Proof.
  apply genv_motive_at; [reflexivity | reflexivity | exact W_empty | exact cper_vvar0_empty | |
    intros G r d tau' xi D _ _; exists 0, empty_rel; apply teq_empty, releq_refl | exact gl_var0_empty].
  split; intros m; exists 1; intros s; [destruct m; cbn; reflexivity || exact I | cbn; reflexivity].
Qed.

Section Emptyrec.
  Variables (phi : list cof) (Gamma : list ty) (C : ty) (u : tm).
  Hypotheses (HC : wf_ty phi (TEmpty :: Gamma) C) (Tu : has_ty phi Gamma u TEmpty)
    (IC : gsem_ty phi (TEmpty :: Gamma) C) (Iu : gsem_tm phi Gamma u TEmpty).
  Variables (Delta : list ty) (tau : nat -> tm) (rho : cenv) (delta : stage).
  Hypothesis Hg : genv phi Gamma Delta tau rho delta.

  Local Notation C0 := (ty_subst (up tau) (ty_dsubst delta C)).
  Local Notation u' := (tm_subst tau (tm_dsubst delta u)).
  Local Notation b := (ceval u rho delta).
  Local Notation c := (ceval (emptyrec C u) rho delta).

  Let Gr : cereg rho := proj1 (proj2 (proj2 (proj2 Hg))).
  Let HG : wf_ctx phi Gamma := proj1 (proj2 Hg).
  Let Rb : creg b := creg_eval u _ delta Gr.
  Let Pb : cper TEmpty rho delta b b := genv_tm_cper _ _ _ _ _ _ _ _ Tu Hg.

  (** The scrutinee is related to what it reads. *)
  Lemma gemptyrec_scrut e : cnf b dvar e -> nf_of Delta TEmpty u' e.
  Proof.
    intros (m & Ht).
    destruct (gsem_tm_inst _ _ _ _ (gsem_W_empty _ _) Iu _ _ _ _ Hg) as (l & Gu).
    destruct (gl_id _ _ _ _ _ _ _ _ Gr Rb Gu) as (P & E & D & He).
    destruct (glu_empty_inv _ _ _ _ _ _ D) as (_ & SE).
    destruct (proj1 (SE _ _ _ _) He) as (_ & Nu).
    apply (proj2 (Nu m)); rewrite (Ht m (Nat.le_refl m)); reflexivity.
  Qed.

  (** The scrutinee is neutral: the [emptyrec] of the readbacks, reflected. *)
  Lemma gemptyrec_ne e L P E : cnf b dvar e ->
    glu L (ty_subst1 u C) rho delta P E ->
    E Delta (ty_subst1 u' C0) (emptyrec C0 u') c.
  Proof.
    intros Ct D.
    destruct (proj1 (cper_empty_iff _ _ _ _ Gr) Pb) as (_ & _ & Bb & _ & _).
    pose proof (cnf_rnf _ _ _ Rb Bb Ct) as Hb.
    pose proof (nf_of_empty_ne _ _ _ (gemptyrec_scrut e Ct)) as Hne.
    destruct IC as (lC & ICl).
    (* The motive's normal type. *)
    pose proof (ICl _ _ _ _ (genv_motive_empty _ _ _ _ _ _ Hg)) as Hm.
    rewrite ty_motive_eq in Hm.
    pose proof (cereg_ccons _ _ (proj1 (cper_reg _ _ _ _ _ (cper_vvar0_empty _ delta Gr)))
      (cereg_ren S _ (cereg_shift dvar _ Gr))) as Gm.
    destruct (gty_at _ _ _ _ _ _ Gm Hm) as (Pm & Em & Dm & Hpm).
    destruct (glu_tyof _ _ _ _ _ _ _ Dm Gm _ _ Hpm) as (TC & Rm & Nm & _).
    pose proof (no_emptyrec _ _ _ _ _ Nm Hne) as Hn.
    pose proof (rcof_emptyrec_ne C u rho delta dvar e TC Gr Hb Rm) as Rc.
    (* Reflection, at the motive's closure under the scrutinee. *)
    destruct (gsem_tm_inst _ _ _ _ (gsem_W_empty _ _) Iu _ _ _ _ Hg) as (lu & Gu).
    pose proof (ICl _ _ _ _ (genv_cons _ _ _ _ _ _ _ _ _ _ Hg (W_empty _ _ HG) Pb
      (genv_tm_tie _ _ _ _ _ _ _ _ Tu Hg) Gu)) as Hu.
    rewrite <- ty_subst1_up in Hu.
    pose proof (cereg_ccons _ _ Rb Gr) as Gc.
    destruct (gty_at _ _ _ _ _ _ Gc Hu) as (P1 & E1 & D1 & Hp1).
    pose proof (cereg_ccons _ _ (creg_shift dvar _ Rb) (cereg_shift dvar _ Gr)) as Gs.
    pose proof (ceenv_ccons _ _ _ _ (comp_eq_sym _ _ (comp_eq_shift_dvar _ Rb))
      (ceenv_sym _ _ (ceenv_shift_dvar _ Gr))) as Es.
    pose proof (seq_sym _ _ (dcomp_id_l delta)) as Sd.
    pose proof (genv_tm_cper _ _ _ _ _ _ _ _ (T_emptyrec _ _ _ _ HC Tu) Hg) as Pc.
    destruct (genv_family_at _ _ _ _ _ _ _ _ _ HC Tu Hg) as (k & C2).
    pose proof (proj1 (cper_teq _ _ _ _ _ _ _ _ _ Gr Gc (cteq_sym _ _ _ _ _ _ _ Gc Gr C2)) Pc) as Pc1.
    pose proof (glu_reflect _ _ _ _ _ _ _ _ _ _ _ (glu_ext _ _ _ _ _ _ _ _ Gc Gs Es Sd D1) Gs Hp1 Hn
      (cper_eenv _ _ _ _ _ _ _ Gc Gs Es Sd Pc1) Rc) as Hr.
    exact (glu_along _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gc Gr C2 Pc D1 D Hr).
  Qed.
End Emptyrec.

Theorem gsem_T_emptyrec phi Gamma C u : wf_ty phi (TEmpty :: Gamma) C -> has_ty phi Gamma u TEmpty ->
  gsem_ty phi (TEmpty :: Gamma) C -> gsem_tm phi Gamma u TEmpty ->
  gsem_tm phi Gamma (emptyrec C u) (ty_subst1 u C).
Proof.
  intros HC Tu IC Iu.
  pose proof (has_ty_wf_ctx _ _ _ _ Tu) as HG.
  destruct (gsem_ty_subst1 _ _ _ _ _ (W_empty _ _ HG) HC Tu (gsem_W_empty _ _) IC Iu) as (L & HL).
  apply (gsem_tm_intro _ _ _ _ L); intros Delta tau rho delta Hg.
  pose proof Hg as (_ & _ & _ & Gr & _).
  destruct (gty_at _ _ _ _ _ _ Gr (HL _ _ _ _ Hg)) as (P & E & D & _).
  exists P, E; split; [exact D |].
  rewrite ty_inst_subst1; cbn [tm_dsubst tm_subst].
  destruct (proj1 (cper_empty_iff _ _ _ _ Gr) (genv_tm_cper _ _ _ _ _ _ _ _ Tu Hg)) as (_ & _ & _ & _ & Hs).
  destruct (Hs dvar) as (t & Ct & _).
  exact (gemptyrec_ne _ _ _ _ HC Tu IC Iu _ _ _ _ Hg _ _ _ _ Ct D).
Qed.

(** * Examples *)

(** The eliminator of the empty type at a variable is glued. *)
Example gsem_emptyrec_var : gsem_tm [] [TEmpty] (emptyrec TBool (var 0)) (ty_subst1 (var 0) TBool).
Proof.
  pose proof (C_cons _ _ _ (C_nil []) (W_empty _ _ (C_nil []))) as Hc.
  pose proof (T_var _ _ _ _ Hc (in_here _ _)) as Hv; cbn in Hv.
  exact (gsem_T_emptyrec _ _ _ _ (W_bool _ _ (C_cons _ _ _ Hc (W_empty _ _ Hc))) Hv (gsem_W_bool _ _)
    (gsem_var _ _ _ _ (in_here [] TEmpty))).
Qed.
