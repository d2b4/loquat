(** The Kan predicate with a decoding of a code on the right in C4's
    completeness model (C4's Norm, part (n3d8g6c4e),
    docs/plans/c4-norm.md): the case with the decoding on the left
    (NbeKanElLeft.v's [ckan_at_el_l]) with the sides swapped, by the
    symmetry of the Kan predicate (NbeKanSelf.v's [ckan_at_sym]). Its
    hypotheses are those of the case on the left, at the swapped sides:
    the left side's Kan predicate with itself at every later stage
    where the code line reads a neutral code, the Kan predicate at the abstractions where the code line reads a code,
    and the stages where it reads a neutral code.

    Source: Written here, with C4's [ckan_at_sym], after C3's
    [ckan_at_sym] (CartesianCircle's NbeKanLineEq.v); C3 has no
    universes.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanElLeft, CartesianUniverses.NbeKanSelf,
    CartesianUniverses.NbeKanIcomPrem, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export NbeKanElLeft.
From Loquat.CartesianUniverses Require Import NbeKanSelf NbeKanIcomPrem.
Import ListNotations.

(** A line with a decoding of a code on the right is Kan, given the
    hypotheses of the case on the left at the swapped sides. *)
Corollary ckan_at_el_r l A c rho rho' delta : cereg rho -> cereg rho' ->
  (forall sigma e, ccne (ceval c (cenv_shift dshift (cenv_shift sigma rho')) (dup (dcomp sigma delta))) dvar e ->
     ckan_at l A A (cenv_shift sigma rho) (cenv_shift sigma rho) (dcomp sigma delta)) ->
  (forall r r1 r' r1' a a' t t' b b', ckan_prem l (TEl c) A rho' rho delta r r1 r' r1' a a' t t' b b' ->
     forall sigma A1 delta1,
     ccode (ceval c (cenv_shift dshift (cenv_shift sigma rho')) (dup (dcomp sigma delta))) dvar A1 delta1 ->
     ckan_at l (ty_abs [] 2 (ty_dsubst delta1 A1)) (ty_dsubst (dup (dcomp sigma delta)) A)
       (el_env c t b (cenv_shift sigma rho') (dcomp sigma delta) A1 delta1) (cenv_shift sigma rho) dvar) ->
  (forall r r1 r' r1' a a' t t' b b', ckan_prem l (TEl c) A rho' rho delta r r1 r' r1' a a' t t' b b' ->
     forall sigma e,
     dim_eqb (dsubst (dcomp sigma delta) r) (dsubst (dcomp sigma delta) r') = false ->
     decide [] (csubst (dcomp sigma delta) a) = false ->
     ccne (ceval c (cenv_shift dshift (cenv_shift sigma rho')) (dup (dcomp sigma delta))) dvar e ->
     exists x, cper (TEl c) (cenv_shift sigma rho') (dcomp sigma (dscons (dsubst delta r') delta)) x
         (comp_shift sigma (ceval (com A r1 r1' a' t' b') rho delta)) /\
       cagree l (uels l) (TEl c) (cenv_shift sigma rho') (dcomp sigma (dscons (dsubst delta r') delta))
         (ceval (com (TEl c) r r' a t b) rho' delta) sigma x) ->
  ckan_at l A (TEl c) rho rho' delta.
Proof.
  intros G G' KR KA KN.
  exact (ckan_at_sym _ _ _ _ _ _ G' G (ckan_at_el_l _ _ _ _ _ _ G' G (el_kr _ _ _ _ _ _ G' G KR) KA KN)).
Qed.
