(** Typing and call-by-value reduction for the multiplicative linear
    λ-calculus. A context gives each de Bruijn index a type when the
    variable is available and [None] when it is not, so the contexts of
    a derivation all have the same length and are split pointwise.

    Source: Written here, following Walker, Substructural Type Systems,
    in Pierce (ed.), Advanced Topics in Types and Programming
    Languages, 2005, chapter 1 (context splitting), restricted to the
    multiplicative connectives of Girard (Linear Logic, TCS 50, 1987)
    and Abramsky (Computational Interpretations of Linear Logic, TCS
    111, 1993).

    System: Linear. Layer: specification.
    Dependencies: Linear.Syntax, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Relations.
From Loquat.Linear Require Import Syntax.
Import ListNotations.

(** * Contexts *)

Definition ctx := list (option ty).

(** No variable is available. *)
Inductive all_none : ctx -> Prop :=
| an_nil : all_none []
| an_cons G : all_none G -> all_none (None :: G).

(** Only [x] is available, at type [A]. *)
Inductive sole : ctx -> nat -> ty -> Prop :=
| sole_here G A : all_none G -> sole (Some A :: G) 0 A
| sole_there G x A : sole G x A -> sole (None :: G) (S x) A.

(** [split G G1 G2]: each variable available in [G] is available in
    exactly one of [G1] and [G2]. *)
Inductive split : ctx -> ctx -> ctx -> Prop :=
| sp_nil : split [] [] []
| sp_none G G1 G2 :
    split G G1 G2 -> split (None :: G) (None :: G1) (None :: G2)
| sp_left A G G1 G2 :
    split G G1 G2 -> split (Some A :: G) (Some A :: G1) (None :: G2)
| sp_right A G G1 G2 :
    split G G1 G2 -> split (Some A :: G) (None :: G1) (Some A :: G2).

(** * Typing *)

(** Every available variable is used exactly once. *)
Inductive has_type : ctx -> tm -> ty -> Prop :=
| T_var G x A :
    sole G x A ->
    has_type G (var x) A
| T_lam G A B t :
    has_type (Some A :: G) t B ->
    has_type G (lam A t) (TLolli A B)
| T_app G G1 G2 A B t u :
    split G G1 G2 ->
    has_type G1 t (TLolli A B) ->
    has_type G2 u A ->
    has_type G (app t u) B
| T_unit G :
    all_none G ->
    has_type G unit TUnit
| T_letu G G1 G2 C t u :
    split G G1 G2 ->
    has_type G1 t TUnit ->
    has_type G2 u C ->
    has_type G (letu t u) C
| T_pair G G1 G2 A B t u :
    split G G1 G2 ->
    has_type G1 t A ->
    has_type G2 u B ->
    has_type G (pair t u) (TTensor A B)
| T_letp G G1 G2 A B C t u :
    split G G1 G2 ->
    has_type G1 t (TTensor A B) ->
    has_type (Some B :: Some A :: G2) u C ->
    has_type G (letp t u) C.

Definition swap (A B : ty) : tm :=
  lam (TTensor A B) (letp (var 0) (pair (var 0) (var 1))).

Example swap_typed A B :
  has_type [] (swap A B) (TLolli (TTensor A B) (TTensor B A)).
Proof.
  unfold swap. apply T_lam.
  eapply T_letp; [apply sp_left, sp_nil | repeat constructor |].
  eapply T_pair; [apply sp_left, sp_right, sp_none, sp_nil | |];
    repeat constructor.
Qed.

(** Discarding an argument is not linear: the variable for [B] would be
    available but unused. *)
Example discard_untyped A B :
  ~ has_type [] (lam A (lam B (var 1))) (TLolli A (TLolli B A)).
Proof.
  intros H. inversion H; subst.
  match goal with H : has_type _ (lam _ _) _ |- _ => inversion H; subst end.
  match goal with H : has_type _ (var _) _ |- _ => inversion H; subst end.
  match goal with H : sole _ _ _ |- _ => inversion H end.
Qed.

(** * Values and reduction *)

Inductive value : tm -> Prop :=
| v_lam A t : value (lam A t)
| v_unit : value unit
| v_pair v w : value v -> value w -> value (pair v w).

Inductive step : tm -> tm -> Prop :=
| S_beta A t v :
    value v -> step (app (lam A t) v) (subst1 v t)
| S_app1 t t' u :
    step t t' -> step (app t u) (app t' u)
| S_app2 v u u' :
    value v -> step u u' -> step (app v u) (app v u')
| S_letu_unit u :
    step (letu unit u) u
| S_letu t t' u :
    step t t' -> step (letu t u) (letu t' u)
| S_pair1 t t' u :
    step t t' -> step (pair t u) (pair t' u)
| S_pair2 v u u' :
    value v -> step u u' -> step (pair v u) (pair v u')
| S_letp_pair v w u :
    value v -> value w -> step (letp (pair v w) u) (subst2 v w u)
| S_letp t t' u :
    step t t' -> step (letp t u) (letp t' u).

(** Reflexive-transitive closure of [step]. *)
Definition steps : tm -> tm -> Prop := clos_refl_trans_1n tm step.

Example swap_steps :
  steps (app (swap TUnit TUnit) (pair unit (lam TUnit (var 0))))
    (pair (lam TUnit (var 0)) unit).
Proof.
  econstructor 2; [apply S_beta; repeat constructor | cbn].
  econstructor 2; [apply S_letp_pair; constructor | constructor].
Qed.
