(** The line of [is_equiv] types along which [coe_is_equiv] (ComU.v) coerces, in C4's gluing family, along
    a line of codes (GluingCodeLine.v): with the line's further dimension skipped ([gcode_line_skip]) it is
    GluingIsEquivPoint.v's type at each later stage and point ([gty_one_is_equiv_line]), and at its generic
    stage ([gty_rel_is_equiv_line]). Part (n4e6c2) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following NbeKanIsEquivFun.v's [ckan_at_line_coe_is_equiv], the same line in the
    completeness model. C3 (CartesianCircle) has no universes.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianUniverses Require Export GluingIsEquivPoint.
From Loquat.CartesianUniverses Require Import NbeKanIcomX EvalSimilar NbeKanIsEquivFun.

(** The line with a further dimension skipped, at a later stage and point. *)
Theorem gcode_line_skip l j U E D Delta u s x : cereg E -> gcode_line l j U E D Delta u ->
  gcode_line l j (tm_dsubst (dup dshift) U) (cenv_shift s E) (dscons x (dcomp s D)) (dctx s Delta) (tm_dsubst (dup s) u).
Proof.
  intros G H.
  pose proof (cereg_shift s _ G) as Gs.
  assert (Eu : forall s' y, tm_dsubst (dscons y s') (tm_dsubst (dup s) u) = tm_dsubst (dscons y (dcomp s' s)) u).
  { intros s' y; rewrite tm_dsubst_comp; apply tm_dsubst_ext; intros [| n]; [reflexivity |].
    unfold dcomp; cbn; rewrite dsubst_comp; reflexivity. }
  assert (Ec : forall s' y, comp_eq (ctube U E D (dcomp s' s) y)
      (ceval U (cenv_shift s' (cenv_shift s E)) (dcomp (dscons y (dcomp s' (dscons x (dcomp s D)))) (dup dshift)))).
  { intros s' y; unfold ctube; apply comp_eq_eval; [exact (ceenv_later _ _ _ G) |].
    intros [| n]; [reflexivity |]; unfold dcomp; cbn; rewrite dsubst_comp; reflexivity. }
  constructor; [exact (proj1 judg_dsubst _ _ (gcl_ctx _ _ _ _ _ _ _ H) s) | |].
  - intros s' y; rewrite Eu, dctx_comp.
    pose proof (gcl_gl _ _ _ _ _ _ _ H (dcomp s' s) y) as Y.
    refine (gl_one_univ_any _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift s' _ Gs) _ Y).
    refine (cper_r_sim _ _ _ _ _ _ (cereg_shift s' _ Gs) (creg_eval _ _ _ (cereg_shift s' _ Gs)) (fun m => eval_dsubst_sim m U _ _ _) _).
    refine (cper_r_eq _ _ _ _ _ _ (cereg_shift s' _ Gs) (creg_eval _ _ _ (cereg_shift s' _ Gs)) (Ec s' y) _).
    exact (gcl_per _ _ _ _ _ _ _ G H (dcomp s' s) y _ _).
  - intros s' y; rewrite Eu, dctx_comp.
    pose proof (gcl_tie _ _ _ _ _ _ _ H (dcomp s' s) y) as Y.
    refine (gtie_csim _ _ _ _ _ (creg_eval _ _ _ (cereg_shift s' _ Gs)) (fun m => eval_dsubst_sim m U _ _ _) _).
    exact (gtie_ext _ _ _ _ _ (creg_eval _ _ _ (cereg_shift s' _ Gs)) (Ec s' y) Y).
Qed.

(** The line of [is_equiv] types along which [coe_is_equiv] coerces. *)
Notation is_equiv_line t r :=
  (is_equiv (TEl (tm_dshift (tm_dsubst1 r t))) (TEl t) (coe_fun (tm_dsubst (dup dshift) t) (dshift_dim r) (dvar 0))).

(** Its instance at a later stage and point. *)
Lemma ty_is_equiv_line_at s x u r :
  ty_dsubst (dscons x s) (is_equiv_line u r) =
  is_equiv (TEl (tm_dsubst1 (dsubst s r) (tm_dsubst (dup s) u))) (TEl (tm_dsubst1 x (tm_dsubst (dup s) u)))
    (coe_fun (tm_dsubst (dup s) u) (dsubst s r) x).
Proof.
  rewrite ty_dsubst_is_equiv, tm_dsubst_coe_fun; cbn [ty_dsubst].
  assert (Ed : dsubst (dscons x s) (dshift_dim r) = dsubst s r).
  { unfold dshift_dim; rewrite dsubst_comp; reflexivity. }
  assert (El : tm_dsubst (dup (dscons x s)) (tm_dsubst (dup dshift) u) = tm_dsubst (dup s) u).
  { rewrite tm_dsubst_comp; apply tm_dsubst_ext; intros [| n]; reflexivity. }
  assert (Es : tm_dsubst (dscons x s) (tm_dshift (tm_dsubst1 r u)) = tm_dsubst1 (dsubst s r) (tm_dsubst (dup s) u)).
  { unfold tm_dshift, tm_dsubst1; rewrite !tm_dsubst_comp; apply tm_dsubst_ext; intros [| n]; [reflexivity |].
    unfold dcomp; cbn; rewrite dsubst_comp; symmetry; apply dsubst_id. }
  assert (Et : tm_dsubst (dscons x s) u = tm_dsubst1 x (tm_dsubst (dup s) u)).
  { unfold tm_dsubst1; rewrite tm_dsubst_comp; apply tm_dsubst_ext; intros [| n]; [reflexivity |].
    unfold dcomp; cbn; rewrite dsubst_comp; symmetry; apply dsubst_id. }
  rewrite Ed, El, Es, Et; reflexivity.
Qed.

Section Line.
Variables (l j : nat) (T : tm) (E : cenv) (D : stage) (Delta : list ty) (u : tm) (r : dim).
Hypotheses (G : cereg E) (H : gcode_line l j T E D Delta u).

Lemma dsubst_skip s x : dsubst (dscons x (dcomp s D)) (dshift_dim r) = dsubst s (dsubst D r).
Proof. unfold dshift_dim, dcomp; rewrite !dsubst_comp; reflexivity. Qed.

(** The line of [is_equiv] types is glued at each later stage and point. *)
Theorem gty_one_is_equiv_line s x : (forall X rho delta, cereg rho -> gkanv j X rho delta) ->
  gty_one j (is_equiv_line T r) (cenv_shift s E) (dscons x (dcomp s D)) (dctx s Delta)
    (ty_dsubst (dscons x s) (is_equiv_line u (dsubst D r))).
Proof.
  intros GK; rewrite ty_is_equiv_line_at.
  pose proof (gty_one_is_equiv _ _ _ _ _ _ _ (dshift_dim r) (dvar 0) (cereg_shift s _ G) (gcode_line_skip _ _ _ _ _ _ _ s x G H) GK) as Gt.
  rewrite tm_dsubst1_dup_src, tm_dsubst1_dup_head, dsubst_skip in Gt; exact Gt.
Qed.

(** And its generic instance is related to its closure. *)
Theorem gty_rel_is_equiv_line :
  gty_rel (dshift_ctx Delta) (is_equiv_line u (dsubst D r)) (is_equiv_line T r) (cenv_shift dshift E) (dup D).
Proof.
  pose proof (gty_rel_is_equiv_point _ _ _ _ _ _ _ (dshift_dim r) (dvar 0) (cereg_shift dshift _ G) (gcode_line_skip _ _ _ _ _ _ _ dshift (dvar 0) G H)) as Gt.
  rewrite tm_dsubst1_dup_src, tm_dsubst1_dup_head, dsubst_skip in Gt; cbn [dsubst] in Gt.
  rewrite tm_dsubst1_dup_head, tm_dsubst1_dup_src in Gt; exact Gt.
Qed.

End Line.

(** * Examples *)

(** The line at the identity stage and at the source point. *)
Example gty_one_is_equiv_line_here l j T E D Delta u r : cereg E -> gcode_line l j T E D Delta u ->
  (forall X rho delta, cereg rho -> gkanv j X rho delta) ->
  gty_one j (is_equiv_line T r) (cenv_shift dvar E) (dscons (dsubst D r) (dcomp dvar D)) (dctx dvar Delta)
    (ty_dsubst (dscons (dsubst D r) dvar) (is_equiv_line u (dsubst D r))).
Proof. intros G H GK; exact (gty_one_is_equiv_line _ _ _ _ _ _ _ r G H dvar (dsubst D r) GK). Qed.
