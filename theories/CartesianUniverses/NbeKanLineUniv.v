(** The Kan predicate of C4's completeness model along the lines that
    have no components (C4's Norm, part (n3d8g7c5a),
    docs/plans/c4-norm.md): the circle against itself
    ([ckan_line_s1]), and a universe against itself, given the
    predicate at the decodings of every tube related at it
    ([cuniv_all], NbeKanUniv.v's [cuniv_lines] at every environment and
    stage), which part (n3d8g7c5b) gives by induction on the level
    ([ckan_line_univ]); and a line against a right side where it is
    against the right side's head under the hypotheses
    ([ckan_line_head_r]).

    Source: Written here, following C3's NbeKanLineAll.v
    (CartesianCircle), whose [ckan_line_head_r] and [ckan_line_s1] it
    restates at a level; the case at the universes is new, C3 having
    none.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanLine,
    CartesianUniverses.NbeKanLineGlue, CartesianUniverses.NbeKanS1,
    CartesianUniverses.NbeKanUniv, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export NbeKanLine NbeKanUniv.
From Loquat.CartesianUniverses Require Import NbeKanLineGlue NbeKanS1.
Import ListNotations.

(** * The right side by its head under the hypotheses *)

(** A line is Kan against a right side where it is against the right
    side's head under the hypotheses. *)
Lemma ckan_line_head_r phi Gamma l A A' : ckan_line phi Gamma l A (ty_head_at phi A') ->
  ckan_line phi Gamma l A A'.
Proof.
  intros K delta tau rho tau' rho' G G' Hs Ht.
  apply (ckan_at_head_eq _ _ (ty_subst tau' (ty_head_at phi A')) _ _ _ _ G G');
    [symmetry; apply ty_head_line_at, Hs | exact (K _ _ _ _ _ G G' Hs Ht)].
Qed.

(** * The circle and the universes *)

Lemma ckan_line_s1 phi Gamma l : ckan_line phi Gamma l TS1 TS1.
Proof. intros delta tau rho tau' rho' G G' _ _; exact (ckan_at_s1 _ _ _ _ G G'). Qed.

(** [cuniv_all j]: the predicate at the decodings of every tube related
    at [TU j], at every environment and stage. *)
Definition cuniv_all (j : nat) : Prop :=
  forall rho rho' delta, cereg rho -> cereg rho' -> cuniv_lines j rho rho' delta.

Lemma ckan_line_univ phi Gamma l j : cuniv_all j ->
  (forall rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta) ->
  ckan_line phi Gamma l (TU j) (TU j).
Proof.
  intros HK HC delta tau rho tau' rho' G G' _ _; exact (ckan_at_univ _ _ _ _ _ G G' (HK _ _ _ G G') (HC _ _ _ G G')).
Qed.
