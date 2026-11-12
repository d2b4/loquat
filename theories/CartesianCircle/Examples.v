(** Examples of the judgments of C3 that C2 does not have: the circle is
    a type, [loop] is an element of it equal to [base] at its endpoints,
    and the eliminator into [bool] is typed and computes on [base], on
    [loop] and on a composition in the circle.

    Source: Written here, following Sterling and Angiuli, Normalization
    for Cubical Type Theory, LICS 2021, arXiv 2101.11479v2, Fig. 2
    (p. 4), whose rules [Typing.v] states, and Fig. 11 (p. 21), whose
    equation on the model's [fhcom] [Typing.v] states at [hcom_S1]; C2's
    [Examples.v] (CartesianGlue) has examples of the rules C3 shares
    with C2.

    System: CartesianCircle. Layer: specification.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export Typing.
Import ListNotations.

(** * The circle and its constructors *)

Example s1_typed phi : wf_ty phi [] TS1.
Proof. apply W_s1, C_nil. Qed.

Example loop_typed phi : has_ty phi [] (tloop (dvar 0)) TS1.
Proof. apply T_loop, C_nil. Qed.

(** [loop] at [0] is [base]. *)
Example loop_end0 phi : tm_eq phi [] (tloop d0) tbase TS1.
Proof.
  apply E_loop_end; [apply C_nil |].
  apply Entailment.E_or_l, Entailment.E_refl.
Qed.

(** * The eliminator into [bool] *)

(** The constant family [bool] over the circle, with [true] at [base]
    and along [loop]. *)
Definition s1_true (x : tm) : tm := s1ind TBool ttrue ttrue x.

Lemma s1_true_typed phi x : has_ty phi [] x TS1 -> has_ty phi [] (s1_true x) TBool.
Proof.
  intros Hx; apply (T_s1ind phi [] TBool ttrue ttrue x).
  - apply W_bool, C_cons; [apply C_nil | apply W_s1, C_nil].
  - apply T_true, C_nil.
  - apply T_true, C_nil.
  - apply E_refl, T_true, C_nil.
  - apply E_refl, T_true, C_nil.
  - exact Hx.
Qed.

Example s1_true_base phi : tm_eq phi [] (s1_true tbase) ttrue TBool.
Proof. apply (E_s1ind_base _ _ TBool), s1_true_typed, T_base, C_nil. Qed.

Example s1_true_loop phi : tm_eq phi [] (s1_true (tloop (dvar 0))) ttrue TBool.
Proof. apply (E_s1ind_loop _ _ TBool), s1_true_typed, T_loop, C_nil. Qed.

(** On a composition in the circle, the eliminator is the composition
    in the motive of its values on the tube and the base. *)
Example s1_true_com phi r r' a t u :
  has_ty phi [] (s1_true (com TS1 r r' a t u)) TBool ->
  tm_eq phi [] (s1_true (com TS1 r r' a t u))
    (com TBool r r' a (s1_true t) (s1_true u)) TBool.
Proof. intros H; exact (E_s1ind_com _ _ TBool _ _ _ _ _ _ _ H). Qed.
