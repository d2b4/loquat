(** The rule of the [s1ind] of a variable without its premise
    ([s1var_rule]): C4's NbeS1indRule.v's [s1v_rule] holds once its case
    [s1per_hcom] does ([s1vrel_hcom_holds]), which NbeS1indSides.v's
    [s1v_sides] gives.

    Source: Written here, following C3's NbeS1indVarRule.v (CartesianCircle),
    unchanged but for C4's relations at the circle and its levels
    (part (n3d8d4b4d) of C4's Norm, docs/plans/c4-norm.md).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeS1indSides,
    CartesianInterval.Instances.

    License: MIT. *)

From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianUniverses Require Export NbeS1indSides.

(** * The rule *)

(** The case [s1per_hcom] of NbeS1indRule.v's induction. *)
Theorem s1vrel_hcom_holds : s1vrel_hcom.
Proof.
  intros c c' r r' a a' _ Hc Hc' IHt IHb IHl IHr IHk IHk' phi Gamma C C' lC delta tau tau' rho rho' sigma
    HK KK _ _ Hs G G' E P P'; cbv zeta; right.
  exact (s1v_sides c c' r r' a a' Hc Hc' IHt IHb IHl IHr IHk IHk' phi Gamma C C' delta tau tau' rho rho' sigma
    HK KK Hs G G' E P P').
Qed.

(** NbeS1indRule.v's [s1v_rule] without its premise: the [s1ind]s of a
    variable under two related substitutions are related. *)
Theorem s1var_rule phi Gamma C C' : csv phi (TS1 :: Gamma) C C' -> ckanv phi (TS1 :: Gamma) C C' ->
  forall delta tau tau' rho rho', Instances.sat delta phi -> cereg rho -> cereg rho' ->
  csub_per (s1vctx C Gamma) delta tau rho tau' rho' ->
  cper (ty_subst (scons (tau 0) tau) (ty_ren (up_ren (fun k => 3 + k)) C)) rho delta
    (ceval (tm_subst tau (s1var C)) rho delta) (ceval (tm_subst tau' (s1var C')) rho' delta).
Proof.
  intros HK KK delta tau tau' rho rho' Hs G G' E.
  destruct (s1v_lvl _ _ _ _ HK) as (lC & HCm & HCl).
  exact (s1v_rule phi Gamma C C' lC HK KK HCm HCl delta tau tau' rho rho' Hs G G' E s1vrel_hcom_holds).
Qed.
