(** Typing and call-by-value reduction for the simply typed λ-calculus
    with booleans, for the variant normalized by evaluation, as in
    `STLC/Typing.v`.

    Source: Written here, following Pierce, Types and Programming
    Languages, 2002, figures 3-1, 8-1 and 9-1, with de Bruijn contexts.

    System: STLC_NbE. Layer: specification.
    Dependencies: STLC_NbE.Syntax, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Relations.
From Loquat.STLC_NbE Require Import Syntax.
Import ListNotations.

(** * Typing *)

(** A context lists the types of the free variables; index [x] has type
    [nth_error Γ x]. *)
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
| T_tru :
    has_type G tru TBool
| T_fls :
    has_type G fls TBool
| T_ite c t e A :
    has_type G c TBool ->
    has_type G t A ->
    has_type G e A ->
    has_type G (ite c t e) A.

Example identity_typed :
  has_type [] (lam TBool (var 0)) (TArr TBool TBool).
Proof. repeat econstructor. Qed.

(** * Values and reduction *)

Inductive value : tm -> Prop :=
| v_lam A t : value (lam A t)
| v_tru : value tru
| v_fls : value fls.

Inductive step : tm -> tm -> Prop :=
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
Definition steps : tm -> tm -> Prop := clos_refl_trans_1n tm step.

Example not_true_steps :
  steps (app (lam TBool (ite (var 0) fls tru)) tru) fls.
Proof.
  econstructor 2; [apply S_beta; constructor |].
  econstructor 2; [apply S_ite_tru |].
  constructor.
Qed.
