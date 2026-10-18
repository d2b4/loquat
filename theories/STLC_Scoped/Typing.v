(** Typing and call-by-value reduction for the scope-indexed simply
    typed λ-calculus with booleans. A context for scope [n] gives a type
    to each of its [n] variables, so a variable always has a type, and
    reduction is defined on closed terms only.

    Source: Written here, following Pierce, Types and Programming
    Languages, 2002, figures 3-1, 8-1 and 9-1, as `STLC/Typing.v` does,
    with contexts as functions on the scope.

    System: STLC_Scoped. Layer: specification.
    Dependencies: STLC_Scoped.Syntax, Stdlib.

    License: MIT. *)

From Stdlib Require Import Relations.
From Loquat.STLC_Scoped Require Import Syntax.

(** * Typing *)

Definition ctx (n : nat) : Type := fin n -> ty.

Definition empty : ctx 0 := fun x => match x with end.

(** The scope and the context are non-uniform parameters, so that
    inverting a typing derivation needs no equalities between them. *)
Inductive has_type (n : nat) (G : ctx n) : tm n -> ty -> Prop :=
| T_var x A :
    G x = A ->
    has_type n G (var x) A
| T_lam A B t :
    has_type (S n) (scons A G) t B ->
    has_type n G (lam A t) (TArr A B)
| T_app A B t u :
    has_type n G t (TArr A B) ->
    has_type n G u A ->
    has_type n G (app t u) B
| T_tru :
    has_type n G tru TBool
| T_fls :
    has_type n G fls TBool
| T_ite c t e A :
    has_type n G c TBool ->
    has_type n G t A ->
    has_type n G e A ->
    has_type n G (ite c t e) A.

Arguments has_type {n} G t A.

Example identity_typed :
  has_type empty (lam TBool (var here)) (TArr TBool TBool).
Proof. repeat econstructor. Qed.

(** * Values and reduction *)

Inductive value : tm 0 -> Prop :=
| v_lam A t : value (lam A t)
| v_tru : value tru
| v_fls : value fls.

Inductive step : tm 0 -> tm 0 -> Prop :=
| S_beta A t v :
    value v ->
    step (app (lam A t) v) (subst1 v t)
| S_app1 t t' u :
    step t t' ->
    step (app t u) (app t' u)
| S_app2 v u u' :
    value v ->
    step u u' ->
    step (app v u) (app v u')
| S_ite_tru t e :
    step (ite tru t e) t
| S_ite_fls t e :
    step (ite fls t e) e
| S_ite c c' t e :
    step c c' ->
    step (ite c t e) (ite c' t e).

(** Reflexive-transitive closure of [step]. *)
Definition steps : tm 0 -> tm 0 -> Prop := clos_refl_trans_1n (tm 0) step.

Example not_true_steps :
  steps (app (lam TBool (ite (var here) fls tru)) tru) fls.
Proof.
  econstructor 2; [apply S_beta; constructor |].
  econstructor 2; [apply S_ite_tru |].
  constructor.
Qed.
