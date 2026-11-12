(** Typing and call-by-value reduction for the graded λ-calculus.
    Typing checks types only; how often variables are used is the
    separate usage judgment of `Graded/Usage.v`.

    Source: Written here, following the rules abs, app, pr and let of
    the GrMini calculus of Orchard, Liepelt and Eades (Quantitative
    Program Reasoning with Graded Modal Types, PACMPL 3 (ICFP), 2019,
    article 110: §3, p. 110:8) with the grades taken out of the
    contexts, so that typing checks types only and the sums and scalings
    of contexts of its Definitions 3.1 and 3.2 are the usage judgment's.
    GrMini's linear assumptions and its rules var, weak and der have no
    counterpart: a variable is looked up in the context, and the arrow
    carries a grade (`Graded/Syntax.v`). Typing separate from usage is
    the form of judgement of `graded-type-theory` (Abel, Danielsson and
    Eriksson, PACMPL 7 (ICFP), 2023, article 220: §2.1, p. 220:4). The
    call-by-value dynamics are those of Pierce, Types and Programming
    Languages, 2002, chapter 9.

    System: Graded. Layer: specification.

    License: MIT. *)

From Stdlib Require Import List Relations.
From Loquat.Graded Require Import Semiring Syntax.
Import ListNotations.

Section Typing.
Context {R : semiring}.
Implicit Types (r : R) (t u v : @tm R).

(** * Typing *)

Definition ctx := list (@ty R).

Inductive has_type (G : ctx) : tm -> ty -> Prop :=
| T_var x A :
    nth_error G x = Some A ->
    has_type G (var x) A
| T_lam r A B t :
    has_type (A :: G) t B ->
    has_type G (lam r A t) (TArr r A B)
| T_app r A B t u :
    has_type G t (TArr r A B) ->
    has_type G u A ->
    has_type G (app t r u) B
| T_unit :
    has_type G unit TUnit
| T_box r A t :
    has_type G t A ->
    has_type G (box r t) (TBox r A)
| T_letbox r A C t u :
    has_type G t (TBox r A) ->
    has_type (A :: G) u C ->
    has_type G (letbox r t u) C.

(** * Values and reduction *)

Inductive value : tm -> Prop :=
| v_lam r A t : value (lam r A t)
| v_unit : value unit
| v_box r v : value v -> value (box r v).

Inductive step : tm -> tm -> Prop :=
| S_beta r r' A t v :
    value v -> step (app (lam r A t) r' v) (subst1 v t)
| S_app1 t t' r u :
    step t t' -> step (app t r u) (app t' r u)
| S_app2 v r u u' :
    value v -> step u u' -> step (app v r u) (app v r u')
| S_box r t t' :
    step t t' -> step (box r t) (box r t')
| S_letbox_box r r' v u :
    value v -> step (letbox r (box r' v) u) (subst1 v u)
| S_letbox r t t' u :
    step t t' -> step (letbox r t u) (letbox r t' u).

(** Reflexive-transitive closure of [step]. *)
Definition steps : tm -> tm -> Prop := clos_refl_trans_1n tm step.

End Typing.

(** * Examples, at the linear grades *)

(** Unboxing an argument and passing its contents to a function that
    discards them: the box is used once, its contents any number of
    times. *)
Definition one : linear := One.
Definition many : linear := Many.

Definition dup : tm :=
  lam one (TBox many TUnit)
    (letbox many (var 0) (app (lam many TUnit unit) many (var 0))).

Example dup_typed :
  has_type [] dup (TArr one (TBox many TUnit) TUnit).
Proof. repeat econstructor. Qed.

Example dup_steps :
  steps (app dup one (box many unit)) unit.
Proof.
  econstructor 2; [apply S_beta; repeat constructor | cbn].
  econstructor 2; [apply S_letbox_box; constructor | cbn].
  econstructor 2; [apply S_beta; constructor | constructor].
Qed.
