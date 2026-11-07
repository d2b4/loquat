(** The rule of the [s1ind] of a variable without its premise
    ([s1var_rule]): C4's NbeS1indRule.v's [s1v_rule] holds once its case
    [s1per_hcom] does ([s1vrel_hcom_holds]), which NbeS1indSides.v's
    [s1v_sides] gives. So, too, NbeS1indSides.v's [s1v_sides_one] holds
    without its inductive hypotheses, from the scrutinee's [s1per] with
    itself ([s1var_side], part (n4d7b3d3b1) of C4's Norm).

    Source: Written here, following C3's NbeS1indVarRule.v (CartesianCircle),
    unchanged but for C4's relations at the circle and its levels
    (part (n3d8d4b4d) of C4's Norm, docs/plans/c4-norm.md); [s1var_side]
    written here.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianUniverses Require Export NbeS1indSides.
From Loquat.CartesianUniverses Require Import NbeSemS1 NbeS1Agree.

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

(** NbeS1indSides.v's [s1v_sides_one] without its inductive hypotheses: at a
    stage where the scrutinee reads a stuck composition, the [s1ind] of a
    variable is related to its own evaluation of [s1ind_comt]. *)
Theorem s1var_side phi Gamma C delta tau rho sigma r r' a :
  csv phi (TS1 :: Gamma) C C -> ckanv phi (TS1 :: Gamma) C C -> Instances.sat delta phi -> cereg rho ->
  csub_per (s1vctx C Gamma) delta tau rho tau rho ->
  chcom (comp_shift sigma (ceval (tau 0) rho delta)) r r' a ->
  cper (ty_subst (scons (tau 0) tau) (ty_ren (up_ren (fun k => 3 + k)) C)) (cenv_shift sigma rho) (dcomp sigma delta)
    (comp_shift sigma (ceval (tm_subst tau (s1var C)) rho delta))
    (ceval (s1ind_comt (ty_dsubst (dcomp sigma delta) (ty_subst (up tau) (ty_ren (up_ren (fun k => 3 + k)) C))) r r' a)
       (cs1env (comp_shift sigma (ceval (tau 0) rho delta)) (comp_shift sigma (ceval (tm_subst tau (var 2)) rho delta))
          (comp_shift sigma (ceval (tm_subst tau (plam (papp (var 1) (dvar 0)))) rho delta)) (cenv_shift sigma rho))
       dvar).
Proof.
  intros HK KK Hs G E H.
  pose proof (creg_shift sigma _ (creg_eval (tau 0) _ delta G)) as RX.
  pose proof (cper_shift _ _ _ _ _ sigma G (proj2 E)) as PX.
  destruct (proj1 (cper_s1_iff _ _ _ _ (cereg_shift _ _ G)) PX) as (_ & _ & P).
  pose proof (s1per_ext _ _ (P dvar) _ _ (comp_eq_shift_dvar _ RX) (comp_eq_shift_dvar _ RX)) as S0.
  destruct (s1per_hcom_inv2 _ _ _ _ _ _ S0 H H) as (_ & St & Sb & Sl & _ & K & _).
  pose proof (s1vrel_s1per s1vrel_hcom_holds) as V.
  exact (s1v_sides_one _ _ r r' a a H H (fun s x Ha => V _ _ (St s x Ha)) (fun s => V _ _ (Sb s))
    (fun s Ha => V _ _ (Sl s Ha)) (fun e e' Q => V _ _ (K e e' Q)) phi Gamma C C delta tau tau rho rho sigma HK KK Hs
    G G E (c1sim_refl _ (proj1 RX)) (c1sim_refl _ (proj1 RX))).
Qed.
