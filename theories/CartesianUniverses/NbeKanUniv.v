(** The Kan predicate of C4's completeness model at a universe (C4's
    Norm, part (n3d8g7c4b3c), docs/plans/c4-norm.md): two compositions
    in [TU j] are related there, a composition is its tube at the target
    where its cofibration holds and its base along a trivial direction
    ([ckan_at_univ]), given the predicate at the lines of the tubes'
    decodings ([cuniv_lines]). A composition in [TU j] evaluates as
    [com_u] (ComU.v), so the congruence is NbeKanUCong.v's
    [urel_com_u], from NbeKanUHyps.v's bundle, and the boundary clauses
    are NbeKanU.v's. A right side with [TU j] as its head along the line
    is Kan as [TU j] ([ckan_at_univ_head]); a decoding on the right
    comes with the predicate at [TEl], as at [bool] (NbeKanBool.v).
    Whether every use of the predicate at [TU j] supplies
    [cuniv_lines] is left to part (n3d8g7c5) (the plan's "Open"
    section); since part (n3d8g7c5b2b2b) the compositions' Kan clauses
    are asked too ([cuhyps_kan], NbeKanUCong.v).

    Source: Written here, following NbeKanBool.v's [ckan_at_bool]. C3
    (CartesianCircle) has no universes. The paper's composition in the
    universe is its Glue type [com_U] (Angiuli, Brunerie, Coquand,
    Harper, Hou (Favonia) and Licata, Syntax and models of Cartesian
    cubical type theory, Mathematical Structures in Computer Science
    31, 2021, published version, §2.12, p. 450).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.ComU, CartesianUniverses.NbeKanU,
    CartesianUniverses.NbeKanUCong, CartesianUniverses.NbeKanGlueOn,
    CartesianUniverses.NbeSemEl, CartesianUniverses.NbeSubstWk, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Import ComU NbeKanU NbeKanGlueOn NbeSemEl NbeSubstWk.
From Loquat.CartesianUniverses Require Export NbeKanUCong.
Import ListNotations.

(** [cuniv_lines]: wherever its cofibration holds, a tube related at
    [TU j] to another at every stage has Kan decodings, at every
    renaming and later stage, as the bundle asks. *)
Definition cuniv_lines (j : nat) (rho rho' : cenv) (delta : stage) : Prop :=
  forall a t t',
  (forall sigma x, Semantics.sat (dcomp sigma delta) a ->
     cper (TU j) (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
       (ctube t rho delta sigma x) (ctube t' rho' delta sigma x)) ->
  forall xi sigma x x', creg x -> creg x' -> Semantics.sat (dcomp sigma delta) a ->
    ckan_at j (TEl (tm_ren S t)) (TEl (tm_ren S t')) (ccons x (cenv_ren xi (cenv_shift sigma rho)))
      (ccons x' (cenv_ren xi (cenv_shift sigma rho'))) (dcomp sigma delta).

(** * The predicate at a universe *)

(** [TU j] along the line on both sides is Kan, at every level, given
    the predicate at the lines of the tubes' decodings. *)
Theorem ckan_at_univ l j rho rho' delta : cereg rho -> cereg rho' -> cuniv_lines j rho rho' delta ->
  cuhyps_kan j rho rho' delta -> ckan_at l (TU j) (TU j) rho rho' delta.
Proof.
  intros G G' HK HC r r1 r' r1' a a' t t' b b' Er Er' Ea _ Hb Ht Htb.
  assert (H : cuhyps j r r1 r' r1' a a' t t' b b' rho rho' delta)
    by exact (conj Er (conj Er' (conj Ea (conj Hb (conj Ht (conj Htb (HK a t t' Ht))))))).
  split; [| split].
  - pose proof (urel_com_u _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' H (proj1 (HC _ _ _ _ _ _ _ _ _ _ H))
                  (proj2 (HC _ _ _ _ _ _ _ _ _ _ H))) as U.
    apply (cper_univ_iff j rho (dscons (dsubst delta r') delta)) in U.
    refine (cper_ccof _ _ _ _ _ _ _ G (creg_eval _ _ _ G) (creg_eval _ _ _ G') _ _ U);
      apply ccof_sym, ccof_unfold; first [exact G | exact G' | intros n e sigma; reflexivity].
  - intros Ha; exact (cper_com_u_tube j r r' a t t' b rho rho' delta G G' Ht Ha).
  - intros Err; exact (cper_com_u_refl j r r' a t b b' rho rho' delta G G' Hb Htb Err).
Qed.

(** So is a right side with [TU j] as its head along the line. *)
Corollary ckan_at_univ_head l j A' rho rho' delta : cereg rho -> cereg rho' -> cuniv_lines j rho rho' delta ->
  cuhyps_kan j rho rho' delta -> ty_head_line A' delta = TU j -> ckan_at l (TU j) A' rho rho' delta.
Proof.
  intros G G' HK HC E; apply ckan_at_head_r; [exact G | exact G' |].
  rewrite E; exact (ckan_at_univ l j rho rho' delta G G' HK HC).
Qed.
