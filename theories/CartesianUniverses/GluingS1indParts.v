(** What the rule of [s1ind] in C4's semantic judgments reads at a scrutinee
    reading a normal form: a normal form at the circle equal to the term or neutral;
    a selected normal form kept at later stages; a glued substitution under the
    motive's binder; and the motive at the line of the branch at [loop]. Part
    (n4d7b2) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingS1indNf.v (CartesianCircle). Departures:
    computations stand where C3 reads a value at each fuel, and the motive at the line
    is crossed along the completeness model's equality of closures, where C3 has
    shapes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingS1Rules, CartesianUniverses.GluingBranch,
    CartesianUniverses.GluingBoolParts, CartesianUniverses.GluingPathParts,
    CartesianUniverses.GluingReflect, CartesianUniverses.GluingParts,
    CartesianUniverses.NbeNeS1ind, CartesianUniverses.NbeSemS1indNe, CartesianUniverses.NbeSemS1,
    CartesianUniverses.NbeSemMotive, CartesianUniverses.NbeDistinct,
    CartesianUniverses.NbeFundamentalEnv,
    CartesianUniverses.NbeShiftLaws, CartesianUniverses.NbeSubst,
    CartesianUniverses.DimStability, CartesianUniverses.ContextLaws,
    CartesianUniverses.NfOfUnique, CartesianUniverses.NfOfInv,
    CartesianUniverses.Presupposition, CartesianUniverses.SyntaxLaws,
    CartesianInterval.Stages, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Stages.
From Loquat.CartesianUniverses Require Export GluingS1Rules GluingBranch NbeNeS1ind.
From Loquat.CartesianUniverses Require Import ContextLaws DimStability GluingBoolParts GluingParts
  GluingPathParts GluingReflect NbeDistinct NbeFundamentalEnv NbeSemMotive NbeSemS1 NbeSemS1indNe NbeShiftLaws
  NbeSubst NfOfInv NfOfUnique Presupposition SyntaxLaws.
Import ListNotations.

(** * Normal forms at the circle *)

Lemma nf_of_s1_base Gamma u : nf_of Gamma TS1 u tbase -> tm_eq [] Gamma u tbase TS1.
Proof.
  intros H; pose proof (has_ty_wf_ctx _ _ _ _ (nf_of_typed _ _ _ _ H)) as HG.
  exact (nf_of_unique _ _ _ _ _ H (nf_base _ _ (Typing.E_refl _ _ _ _ (T_base _ _ HG)))).
Qed.

Lemma nf_of_s1_loop Gamma u j : nf_of Gamma TS1 u (tloop (dvar j)) -> tm_eq [] Gamma u (tloop (dvar j)) TS1.
Proof.
  intros H; pose proof (has_ty_wf_ctx _ _ _ _ (nf_of_typed _ _ _ _ H)) as HG.
  exact (nf_of_unique _ _ _ _ _ H (nf_loop _ _ _ (Typing.E_refl _ _ _ _ (T_loop _ _ _ HG)))).
Qed.

(** A normal form at the circle that selects no branch and is not a composition is
    neutral. *)
Lemma nf_of_s1_ne Gamma u e : nf_of Gamma TS1 u e -> ~ s1sel e -> gs1_head e -> ne_of Gamma u e TS1.
Proof.
  intros H Hs Hh; destruct (nf_of_inv _ _ _ _ H) as (w0 & A0 & Hr & E & EA).
  destruct e; cbn in Hr; try contradiction;
    try match goal with Hr : match ?T with _ => _ end |- _ => destruct T; cbn in Hr end;
    try (destruct Hr as [_ Hr]; exact (no_conv _ _ _ _ _ _ Hr E EA));
    repeat match goal with Hr : exists _, _ |- _ => destruct Hr as [? Hr] end;
    repeat match goal with Hr : _ /\ _ |- _ => destruct Hr as [? Hr] end; subst;
    try (exfalso; discriminate (ty_eq_former _ _ _ _ _ EA eq_refl eq_refl)).
  all: try (exact (no_conv _ _ _ _ _ _ Hr E EA)).
  all: try solve [exfalso; exact Hh].
  all: try match goal with He : nfglue_of _ _ _ _ _ _ _ _ _ |- _ =>
    inversion He; subst; exfalso; eapply (ty_eq_glue_base _ _ _ _ _ TS1 (or_intror eq_refl)); eauto end.
  all: try solve [exfalso; apply Hs; left; reflexivity].
  all: try solve [exfalso; apply Hs; right; eexists; reflexivity].
Qed.

(** * A selected normal form at later stages *)

Lemma s1_sel_stab rho delta X t : cereg rho -> cper TS1 rho delta X X -> crnf X t -> s1canon t ->
  forall s, crnf (comp_shift s X) (s1act s t).
Proof.
  intros Gr P Hc Hs s.
  destruct (proj1 (cper_s1_iff _ _ _ _ Gr) P) as (R & _ & H).
  pose proof (crnf_ext _ _ _ (comp_eq_sym _ _ (comp_eq_shift_dvar _ R)) Hc) as Hd.
  pose proof (H dvar) as Hp; inversion Hp as [c0 c1 t0 H1 H2 S1 S2 | c0 c1 r r' a a' Hh]; subst;
    [| exfalso; exact (crnf_chcom _ _ _ _ _ Hd Hh)].
  rewrite (crnf_unique _ _ _ Hd H1) in Hs |- *.
  exact (crnf_ext _ _ _ (comp_eq_shift _ _ _ (comp_eq_shift_dvar _ R)) (S1 Hs s)).
Qed.

(** [base], read by a computation that reads it at every stage, and in the model. *)
Lemma cper_base_eval rho delta X : cereg rho -> creg X -> (forall s, crnf (comp_shift s X) tbase) ->
  cper TS1 rho delta X (ceval tbase rho delta).
Proof.
  intros Gr RX Hc; apply cper_s1_nf; [exact Gr | exact RX | apply creg_eval, Gr |].
  intros s; exists tbase; split; [apply Hc | split; [apply crnf_eval_base | split]];
    intros _ s'; cbn [s1act]; [| exists 1; intros [| m] Hm; [inversion Hm | reflexivity]].
  apply (crnf_ext _ _ _ (comp_eq_sym _ _ (comp_eq_shift_comp s' s _ RX))), Hc.
Qed.

Lemma creg_vbase : creg (fun _ _ => RNf tbase).
Proof. split; [intros m m' _ sigma; apply rle_refl | intros m; apply (vrel_nf tbase)]. Qed.

Lemma crnf_vbase s : crnf (comp_shift s (fun _ _ => RNf tbase)) tbase.
Proof. exists 0; intros m _; reflexivity. Qed.

(** * Under the motive's binder *)

Lemma gl_var0_s1 l rho delta Delta : cereg rho -> wf_ctx [] (TS1 :: Delta) ->
  gl l TS1 rho delta (TS1 :: Delta) TS1 (var 0) (fun _ => vvar0).
Proof.
  intros Gr Wc s.
  eexists; eexists; split; [apply glu_s1; [apply gty_same_refl | apply gtm_same_refl] |].
  assert (Hv : has_ty [] (dctx s (TS1 :: Delta)) (var 0) TS1).
  { exact (T_var _ _ _ _ (wf_ctx_dsubst s _ Wc) (in_ctx_dsubst s _ _ _ (in_here _ _))). }
  split.
  - refine (conj (proj1 (cper_reg _ _ _ _ _ (cper_vvar0 rho delta Gr))) (conj Hv _)).
    exact (tyof_s1_self _ _ _ (wf_ctx_dsubst s _ Wc)).
  - apply (gs1_nf _ _ _ (var 0)); [exists 0; intros m _; reflexivity | exact I |].
    apply nf_ne_s1, no_var, Hv.
Qed.

Lemma genv_motive_s1 phi Gamma Delta tau rho delta : genv phi Gamma Delta tau rho delta ->
  genv phi (TS1 :: Gamma) (TS1 :: Delta) (scons (var 0) (fun n => tm_ren S (tm_dsubst dvar (tau n))))
    (ccons (fun _ => vvar0) (cenv_ren S (cenv_shift dvar rho))) (dcomp dvar delta).
Proof.
  intros Hg; pose proof Hg as (_ & HG & HD & Gr & _).
  assert (Wc : wf_ctx [] (TS1 :: Delta)) by exact (C_cons _ _ _ HD (W_s1 _ _ HD)).
  assert (Hxi : ren_ok S (dctx dvar Delta) (TS1 :: Delta)) by (rewrite dctx_id; exact (ren_ok_shift _ _)).
  pose proof (genv_later dvar S _ _ _ _ _ _ _ Hg Hxi Wc) as Hg1.
  pose proof (cereg_ren S _ (cereg_shift dvar _ Gr)) as G1.
  assert (Hv : in_ctx (TS1 :: Delta) 0 TS1) by exact (in_here _ _).
  apply (genv_cons _ _ _ _ _ _ _ _ _ 0 Hg1 (W_s1 _ _ HG) (cper_vvar0 _ _ G1)).
  - refine (gtie_ccof _ _ _ _ _ (proj1 (cper_reg _ _ _ _ _ (cper_vvar0 _ delta G1))) _
      (gtie_var _ _ _ TS1 _ (dcomp dvar delta) G1 Hv _)).
    + split; intros m; exists 1; intros s; [destruct m; cbn; reflexivity || exact I | cbn; reflexivity].
    + intros tau' xi D _ _; exists 0, s1_rel; apply teq_s1, releq_refl.
  - exact (gl_var0_s1 _ _ _ _ G1 Wc).
Qed.

(** * The motive at the line of the branch at [loop] *)

(** The closure of the branch's type at a dimension is the motive's under [loop]
    there. *)
Lemma cteq_loop_line phi Gamma Delta tau rho delta C r : wf_ty phi (TS1 :: Gamma) C ->
  genv phi Gamma Delta tau rho delta ->
  exists k, cteq k (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) rho (dscons r delta)
    C (ccons (ceval (tloop (dvar 0)) rho (dscons r delta)) rho) delta.
Proof.
  intros HC Hg; pose proof Hg as (_ & HG & _ & Gr & _).
  pose proof (genv_line r _ _ _ _ _ _ Hg) as Hl.
  pose proof Hl as (_ & HG' & _).
  pose proof (wf_ty_dshift _ _ _ HC) as HC'; cbn [map] in HC'.
  destruct (genv_family_at _ _ _ _ _ _ _ _ _ HC' (T_loop _ _ (dvar 0) HG') Hl) as (k & F).
  assert (Gx : cereg (ccons (ceval (tloop (dvar 0)) rho (dscons r delta)) rho))
    by (apply cereg_ccons; [apply creg_eval, Gr | exact Gr]).
  exists k.
  pose proof (cteq_sym _ _ _ _ _ _ _ Gx Gr F) as Fs.
  rewrite <- (ty_dsubst_id (ty_subst1 _ _)) in Fs; unfold ty_dshift in Fs.
  apply (proj1 (cteq_ty_dsubst _ _ _ _ _ _ _ _ _ Gr Gx)) in Fs.
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gr Gx Gr Gx (ceenv_refl _) (dcomp_id_r _) (ceenv_refl _) (Stages.dshift_seq _ _) Fs).
Qed.

(** One level for the motive at every glued substitution, at related scrutinees. *)
Lemma genv_family_both phi Gamma C : wf_ty phi (TS1 :: Gamma) C ->
  exists l, forall Delta tau rho delta y y', genv phi Gamma Delta tau rho delta ->
    cper TS1 rho delta y y' -> cteq l C (ccons y rho) delta C (ccons y' rho) delta.
Proof.
  intros HC; destruct (proj2 (csem_ty_eq_of _ _ _ _ (TE_refl _ _ _ HC))) as (l & Hl).
  exists l; intros Delta tau rho delta y y' (Hs & _ & _ & Gr & Hp & _) P.
  pose proof (cmot_up _ _ _ _ _ _ Hl _ _ _ _ _ _ _ Hs Gr Gr Hp P) as H.
  assert (Eu : ty_subst (up var) C = C).
  { rewrite <- (ty_subst_id C) at 2; apply ty_subst_ext; intros [| n]; reflexivity. }
  rewrite Eu in H; exact H.
Qed.
