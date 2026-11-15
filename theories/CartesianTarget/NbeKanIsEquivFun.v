(** The functions of the line of [is_equiv] types along which
    [coe_is_equiv] (ComU.v) coerces, in C5's completeness model: where the
    cofibration [α] of a composition in a universe holds, [coe_fun]
    from [r'] to the line's point is related along the line at the
    functions between its codes' decodings ([cper_coe_fun_line]), so
    the line is Kan there ([ckan_at_line_coe_is_equiv], by
    NbeKanIsEquivLine.v's [ckan_at_line_is_equiv]). The coercion's
    target is the line's point, which no dimension of the bundle's
    stage names, so the bundle's Kan predicate at the tube's
    decodings, taken at that stage, does not reach it. The predicate
    comes instead from NbeKanLineEl.v's [cuniv_all_el], at the stage
    of the point, for the tube with that point skipped
    ([cper_tube_dup]), and [coe_fun] along related lines of codes is
    related (NbeKanCoeFun.v's [cper_coe_fun]). The function type is
    equal at every pair reached ([cteq_fun_line], by NbeEquivContr.v's
    [cteq_fun_reached]). A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbeKanIsEquivFun.v
    (CartesianUniverses), whose header gives the sources.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export NbeKanCoeFun.
From Loquat.CartesianTarget Require Import EvalSimilar ComU.

(** * The functions along the line *)

Section Fun.

Variables (j : nat) (r' r1' : dim) (a : cof) (t t' : tm) (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho').
Hypothesis Er' : dsubst delta r' = dsubst delta r1'.
Hypothesis Ht : forall sigma x, Semantics.sat (dcomp sigma delta) a ->
  cper (TU j) (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
    (ctube t rho delta sigma x) (ctube t' rho' delta sigma x).
Hypothesis Ha : Semantics.sat delta a.

Lemma seq_dup_dshift_at z s x sigma :
  seq (dscons z (dcomp (dcomp s sigma) delta)) (dcomp (dscons z (dcomp s (dscons x (dcomp sigma delta)))) (dup dshift)).
Proof.
  intros [| n]; [reflexivity |]; unfold dcomp; cbn; rewrite dsubst_comp; reflexivity.
Qed.

(** The line [t] with the point of the outer line skipped is related
    at [TU j] at every later stage and point. *)
Lemma cper_tube_dup sigma x s z :
  cper (TU j) (cenv_shift s (cenv_shift sigma rho)) (dscons z (dcomp s (dscons x (dcomp sigma delta))))
    (ctube (tm_dsubst (dup dshift) t) (cenv_shift sigma rho) (dscons x (dcomp sigma delta)) s z)
    (ctube (tm_dsubst (dup dshift) t') (cenv_shift sigma rho') (dscons x (dcomp sigma delta)) s z).
Proof.
  pose proof (Ht (dcomp s sigma) z (NbeStageCases.sat_later _ _ _ Ha)) as H.
  assert (Gs : cereg (cenv_shift s (cenv_shift sigma rho))) by reg.
  assert (Gs' : cereg (cenv_shift s (cenv_shift sigma rho'))) by reg.
  apply (cper_univ_move _ (cenv_shift (dcomp s sigma) rho) (dscons z (dcomp (dcomp s sigma) delta))).
  unfold ctube.
  refine (cper_l_sim _ _ _ _ _ _ (cereg_shift _ _ G) (creg_eval _ _ _ Gs) (fun m => eval_dsubst_sim m t _ _ _) _).
  refine (cper_r_sim _ _ _ _ _ _ (cereg_shift _ _ G) (creg_eval _ _ _ Gs') (fun m => eval_dsubst_sim m t' _ _ _) _).
  refine (cper_l_eq _ _ _ _ _ _ (cereg_shift _ _ G) (creg_eval _ _ _ Gs)
    (comp_eq_eval _ _ _ _ _ (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G)) (seq_dup_dshift_at _ _ _ _)) _).
  exact (cper_r_eq _ _ _ _ _ _ (cereg_shift _ _ G) (creg_eval _ _ _ Gs')
    (comp_eq_eval _ _ _ _ _ (ceenv_sym _ _ (ceenv_shift_comp _ _ _ G')) (seq_dup_dshift_at _ _ _ _)) H).
Qed.

(** The functions' types along the line are equal at every renaming of
    every later stage. *)
Lemma cteq_fun_line sigma x :
  cteq j (TPi (TEl (tm_dshift (tm_dsubst1 r' t))) (ty_ren S (TEl t))) (cenv_shift sigma rho)
    (dscons x (dcomp sigma delta))
    (TPi (TEl (tm_dshift (tm_dsubst1 r1' t'))) (ty_ren S (TEl t'))) (cenv_shift sigma rho')
    (dscons x (dcomp sigma delta)).
Proof.
  assert (Gs : cereg (cenv_shift sigma rho)) by reg.
  assert (Gs' : cereg (cenv_shift sigma rho')) by reg.
  apply cteq_fun_reached; [exact Gs | exact Gs' | |]; apply kreach_cteq_el; try assumption.
  - exact (cper_line_src j r' r1' a t t' rho rho' delta G G' Er' Ht sigma x (NbeStageCases.sat_later _ _ _ Ha)).
  - exact (Ht sigma x (NbeStageCases.sat_later _ _ _ Ha)).
Qed.

Lemma seq_dup_head X : seq (dcomp (dscons (X 0) X) (dup dshift)) X.
Proof. intros [| n]; reflexivity. Qed.

(** The line's ends, with the point skipped. *)
Lemma tm_dsubst1_dup_src (r : dim) (u : tm) :
  tm_dsubst1 (dshift_dim r) (tm_dsubst (dup dshift) u) = tm_dshift (tm_dsubst1 r u).
Proof.
  unfold tm_dsubst1, tm_dshift; rewrite !tm_dsubst_comp; apply tm_dsubst_ext.
  intros [| n]; reflexivity.
Qed.

Lemma tm_dsubst1_dup_head (u : tm) : tm_dsubst1 (dvar 0) (tm_dsubst (dup dshift) u) = u.
Proof.
  unfold tm_dsubst1; rewrite tm_dsubst_comp; transitivity (tm_dsubst dvar u); [apply tm_dsubst_ext | apply tm_dsubst_id].
  intros [| n]; reflexivity.
Qed.

(** [coe_fun] from [r'] to the point of the line is related along it
    at the functions between the decodings of its codes. *)
Theorem cper_coe_fun_line sigma x :
  cper (TPi (TEl (tm_dshift (tm_dsubst1 r' t))) (ty_ren S (TEl t))) (cenv_shift sigma rho)
    (dscons x (dcomp sigma delta))
    (ceval (coe_fun (tm_dsubst (dup dshift) t) (dshift_dim r') (dvar 0)) (cenv_shift sigma rho)
       (dscons x (dcomp sigma delta)))
    (ceval (coe_fun (tm_dsubst (dup dshift) t') (dshift_dim r1') (dvar 0)) (cenv_shift sigma rho')
       (dscons x (dcomp sigma delta))).
Proof.
  assert (Gs : cereg (cenv_shift sigma rho)) by reg.
  assert (Gs' : cereg (cenv_shift sigma rho')) by reg.
  assert (Eq : dsubst (dscons x (dcomp sigma delta)) (dshift_dim r') = dsubst (dscons x (dcomp sigma delta)) (dshift_dim r1')).
  { unfold dshift_dim; rewrite !dsubst_comp; unfold dcomp; cbn; rewrite <- !dsubst_comp, Er'; reflexivity. }
  pose proof (cper_coe_fun j (tm_dsubst (dup dshift) t) (tm_dsubst (dup dshift) t') _ _ (dscons x (dcomp sigma delta))
    (dshift_dim r') (dshift_dim r1') (dvar 0) (dvar 0) Gs Gs' (cper_tube_dup sigma x) Eq eq_refl) as P.
  rewrite tm_dsubst1_dup_src, tm_dsubst1_dup_head in P; exact P.
Qed.

(** So the line of [is_equiv] types along which [coe_is_equiv]
    coerces is Kan where the cofibration holds. *)
Corollary ckan_at_line_coe_is_equiv l :
  ckan_at l (is_equiv (TEl (tm_dshift (tm_dsubst1 r' t))) (TEl t)
      (coe_fun (tm_dsubst (dup dshift) t) (dshift_dim r') (dvar 0)))
    (is_equiv (TEl (tm_dshift (tm_dsubst1 r1' t'))) (TEl t')
      (coe_fun (tm_dsubst (dup dshift) t') (dshift_dim r1') (dvar 0))) rho rho' delta.
Proof. exact (ckan_at_line_is_equiv j r' r1' a t t' rho rho' delta G G' Er' Ht l _ _ Ha cper_coe_fun_line). Qed.

End Fun.
