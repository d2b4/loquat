(** Typing and call-by-value reduction for Fuzz. Typing checks types
    only; the sensitivity of a term to each variable is the separate
    judgment of `Fuzz/Sensitivity.v`.

    Source: Written here, following the typing rules of Reed and Pierce
    (Distance Makes the Types Grow Stronger, ICFP 2010, author's copy),
    Fig. 2 (p. 5), at the types of `Fuzz/Syntax.v`, with the
    sensitivity annotations of contexts moved to a separate judgment,
    as in `Graded/Typing.v`, and the call-by-value dynamics of Pierce,
    Types and Programming Languages, 2002, chapter 9: a small-step
    reduction, where the paper's evaluation is big-step (Fig. 3, p. 5).

    System: Fuzz. Layer: specification.

    License: MIT. *)

From Stdlib Require Import QArith List Relations.
From Loquat.Fuzz Require Import Grade Syntax.
Import ListNotations.

(** * Typing *)

Definition ctx := list ty.

Inductive has_type (G : ctx) : tm -> ty -> Prop :=
| T_var x A :
    nth_error G x = Some A ->
    has_type G (var x) A
| T_lam A B t :
    has_type (A :: G) t B ->
    has_type G (lam A t) (TArr A B)
| T_app A B t u :
    has_type G t (TArr A B) ->
    has_type G u A ->
    has_type G (app t u) B
| T_pair A B t u :
    has_type G t A ->
    has_type G u B ->
    has_type G (pair t u) (TTensor A B)
| T_letpair A B C t u :
    has_type G t (TTensor A B) ->
    has_type (B :: A :: G) u C ->
    has_type G (letpair t u) C
| T_box s A t :
    has_type G t A ->
    has_type G (box s t) (TBang s A)
| T_letbox s A C t u :
    has_type G t (TBang s A) ->
    has_type (A :: G) u C ->
    has_type G (letbox s t u) C
| T_const q :
    has_type G (const q) TNum
| T_add t u :
    has_type G t TNum ->
    has_type G u TNum ->
    has_type G (add t u) TNum.

(** * Values and reduction *)

Inductive value : tm -> Prop :=
| v_lam A t : value (lam A t)
| v_pair v w : value v -> value w -> value (pair v w)
| v_box s v : value v -> value (box s v)
| v_const q : value (const q).

Inductive step : tm -> tm -> Prop :=
| S_beta A t v :
    value v -> step (app (lam A t) v) (subst1 v t)
| S_app1 t t' u :
    step t t' -> step (app t u) (app t' u)
| S_app2 v u u' :
    value v -> step u u' -> step (app v u) (app v u')
| S_pair1 t t' u :
    step t t' -> step (pair t u) (pair t' u)
| S_pair2 v u u' :
    value v -> step u u' -> step (pair v u) (pair v u')
| S_letpair_pair v w u :
    value v -> value w -> step (letpair (pair v w) u) (subst2 v w u)
| S_letpair t t' u :
    step t t' -> step (letpair t u) (letpair t' u)
| S_box s t t' :
    step t t' -> step (box s t) (box s t')
| S_letbox_box s s' v u :
    value v -> step (letbox s (box s' v) u) (subst1 v u)
| S_letbox s t t' u :
    step t t' -> step (letbox s t u) (letbox s t' u)
| S_add1 t t' u :
    step t t' -> step (add t u) (add t' u)
| S_add2 v u u' :
    value v -> step u u' -> step (add v u) (add v u')
| S_add_const a b :
    step (add (const a) (const b)) (const (a + b)).

(** Reflexive-transitive closure of [step]. *)
Definition steps : tm -> tm -> Prop := clos_refl_trans_1n tm step.

(** * Examples *)

(** Doubling a number is 2-sensitive: it takes its argument in a box
    that may be used twice. *)
Definition double : tm :=
  lam (TBang two TNum) (letbox two (var 0) (add (var 0) (var 0))).

Example double_typed :
  has_type [] double (TArr (TBang two TNum) TNum).
Proof. repeat econstructor. Qed.

Example double_steps :
  steps (app double (box two (const 3))) (const (3 + 3)).
Proof.
  econstructor 2; [apply S_beta; repeat constructor | cbn].
  econstructor 2; [apply S_letbox_box; constructor | cbn].
  econstructor 2; [apply S_add_const | constructor].
Qed.
