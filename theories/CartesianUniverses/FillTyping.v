(** Filling and coercion in C4: when a [com] has its premises, so
    does the filling of its tube and base to a fresh dimension, which
    has the type of the line and is the base at [r], the tube on [α],
    and the [com] to [s] at [s]; coercion, the [com] with an empty
    tube, has its premises when its base has the line's type at [r].

    Source: Written here, following C3's FillTyping.v
    (CartesianCircle), and through it C2's (CartesianGlue) and C1c's
    (CartesianPiSigma), whose statements and proofs hold unchanged over
    C4's judgments, for the filling and coercion of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.7 (pp. 442 and 444), which
    defines them by [com] and lists the three boundaries of filling
    (p. 442), two of which [fill_base] and [fill_tube] prove here; the
    third is [ComLaws.v]'s [fill_dsubst1].
    The proofs are LibCubical.FillTyping's, taken at this row's
    judgments.

    System: CartesianUniverses. Layer: syntactic metatheory.
    Dependencies: CartesianUniverses.KanTyping, LibCubical.FillTyping, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export KanTyping.
From Loquat.LibCubical Require FillTyping.
Import ListNotations.

(** * Filling and coercion

    The lemmas below are LibCubical.FillTyping's, taken at C1a's and
    this row's syntax, judgments, definitions and rules: [gen x]
    applies the library's [x] to them. *)

Local Notation gen x := (x dim cof dvar dsubst dscons dshift dup dshift_dim
  csubst cshift cshift_ctx ceq cbot entails cof_le
  ty tm ty_dsubst tm_dsubst ty_dshift tm_dshift ty_dsubst1 tm_dsubst1
  dshift_ctx abort com fill coe wf_ty has_ty tm_eq kan_ok
  (fun _ => eq_refl) (fun _ => eq_refl) (fun _ => eq_refl) eq_refl
  dvar0_dup_dshift E_hyp Entailment.E_refl cof_le_tl
  (fun _ => eq_refl) (fun _ => eq_refl) (fun _ _ => eq_refl) (fun _ _ => eq_refl)
  (fun _ => eq_refl) (fun _ _ _ _ _ => eq_refl) (fun _ => eq_refl)
  (fun _ _ _ _ => eq_refl) (fun _ _ _ _ _ _ _ _ => eq_refl)
  ty_dsubst_ext tm_dsubst_ext ty_dsubst_id tm_dsubst_id ty_dsubst_comp
  tm_dsubst_comp fill_dsubst1 kan_ok_dsubst has_ty_kan
  (proj1 (proj2 judg_cof_le)) has_ty_cof_weaken T_abort E_sym Typing.E_absurd
  E_com_refl E_com_tube).

Definition kan_ok_fill := gen LibCubical.FillTyping.kan_ok_fill.
Definition ty_dsubst1_fill := gen LibCubical.FillTyping.ty_dsubst1_fill.
Definition has_ty_fill := gen LibCubical.FillTyping.has_ty_fill.
Definition tm_dsubst1_fill_tube := gen LibCubical.FillTyping.tm_dsubst1_fill_tube.

(** At [r] the filler is the base, and on [α] the tube. *)
Definition fill_base := gen LibCubical.FillTyping.fill_base.
Definition fill_tube := gen LibCubical.FillTyping.fill_tube.

Definition kan_ok_coe := gen LibCubical.FillTyping.kan_ok_coe.
Definition has_ty_coe := gen LibCubical.FillTyping.has_ty_coe.
