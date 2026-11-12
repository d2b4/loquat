(** Typing and call-by-value reduction for System T with products and
    sums.

    Source: Written here, following Harper, Practical Foundations for
    Programming Languages, 2nd ed., 2016 (the author's abbreviated
    online edition), rules (9.1)–(9.3), (10.1)–(10.2) and (11.1)–(11.2)
    (pp. 74–75, 84 and 89–90), the statics and the eager dynamics with
    call-by-value application, with de Bruijn contexts. It differs at
    the recursor: [nrec z s n] takes its step function as a term of
    type [TArr TNat (TArr A A)] where rule (9.1d) binds the predecessor
    and the result in [e1], and [nrec z s (suc v)] steps to
    [app (app s v) (nrec z s v)], whose recursive call is evaluated
    before the step function receives it, where rule (9.3g) substitutes
    the recursion unevaluated. It has no unit or void type, and an injection carries
    only the other summand's type where the book's carries both.

    System: SystemT. Layer: specification.

    License: MIT. *)

From Stdlib Require Import List Relations.
From Loquat.SystemT Require Import Syntax.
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
| T_tup A B t u :
    has_type G t A ->
    has_type G u B ->
    has_type G (tup t u) (TProd A B)
| T_prj1 A B t :
    has_type G t (TProd A B) ->
    has_type G (prj1 t) A
| T_prj2 A B t :
    has_type G t (TProd A B) ->
    has_type G (prj2 t) B
| T_inj1 A B t :
    has_type G t A ->
    has_type G (inj1 B t) (TSum A B)
| T_inj2 A B t :
    has_type G t B ->
    has_type G (inj2 A t) (TSum A B)
| T_cse A B C t u1 u2 :
    has_type G t (TSum A B) ->
    has_type (A :: G) u1 C ->
    has_type (B :: G) u2 C ->
    has_type G (cse t u1 u2) C
| T_zro :
    has_type G zro TNat
| T_suc t :
    has_type G t TNat ->
    has_type G (suc t) TNat
| T_nrec A z s n :
    has_type G z A ->
    has_type G s (TArr TNat (TArr A A)) ->
    has_type G n TNat ->
    has_type G (nrec z s n) A.

(** Addition, by recursion on the first argument. *)
Definition plus : tm :=
  lam TNat (lam TNat
    (nrec (var 0) (lam TNat (lam TNat (suc (var 0)))) (var 1))).

Example plus_typed :
  has_type [] plus (TArr TNat (TArr TNat TNat)).
Proof. repeat econstructor. Qed.

Example swap_typed A B :
  has_type [] (lam (TSum A B) (cse (var 0) (inj2 B (var 0)) (inj1 A (var 0))))
    (TArr (TSum A B) (TSum B A)).
Proof. repeat econstructor. Qed.

(** * Values and reduction *)

Inductive value : tm -> Prop :=
| v_lam A t : value (lam A t)
| v_tup v1 v2 : value v1 -> value v2 -> value (tup v1 v2)
| v_inj1 B v : value v -> value (inj1 B v)
| v_inj2 A v : value v -> value (inj2 A v)
| v_zro : value zro
| v_suc v : value v -> value (suc v).

Inductive step : tm -> tm -> Prop :=
| S_beta A t v :
    value v -> step (app (lam A t) v) (subst1 v t)
| S_app1 t t' u :
    step t t' -> step (app t u) (app t' u)
| S_app2 v u u' :
    value v -> step u u' -> step (app v u) (app v u')
| S_tup1 t t' u :
    step t t' -> step (tup t u) (tup t' u)
| S_tup2 v u u' :
    value v -> step u u' -> step (tup v u) (tup v u')
| S_prj1 t t' :
    step t t' -> step (prj1 t) (prj1 t')
| S_prj1_tup v1 v2 :
    value v1 -> value v2 -> step (prj1 (tup v1 v2)) v1
| S_prj2 t t' :
    step t t' -> step (prj2 t) (prj2 t')
| S_prj2_tup v1 v2 :
    value v1 -> value v2 -> step (prj2 (tup v1 v2)) v2
| S_inj1 B t t' :
    step t t' -> step (inj1 B t) (inj1 B t')
| S_inj2 A t t' :
    step t t' -> step (inj2 A t) (inj2 A t')
| S_cse t t' u1 u2 :
    step t t' -> step (cse t u1 u2) (cse t' u1 u2)
| S_cse_inj1 B v u1 u2 :
    value v -> step (cse (inj1 B v) u1 u2) (subst1 v u1)
| S_cse_inj2 A v u1 u2 :
    value v -> step (cse (inj2 A v) u1 u2) (subst1 v u2)
| S_suc t t' :
    step t t' -> step (suc t) (suc t')
| S_nrec z s n n' :
    step n n' -> step (nrec z s n) (nrec z s n')
| S_nrec_zro z s :
    step (nrec z s zro) z
| S_nrec_suc z s v :
    value v -> step (nrec z s (suc v)) (app (app s v) (nrec z s v)).

(** Reflexive-transitive closure of [step]. *)
Definition steps : tm -> tm -> Prop := clos_refl_trans_1n tm step.

Example plus_one_one :
  steps (app (app plus (suc zro)) (suc zro)) (suc (suc zro)).
Proof.
  unfold plus.
  repeat (econstructor 2; [solve [eauto 10 using step, value] | cbn]).
  constructor.
Qed.

Example swap_steps :
  steps (cse (inj1 TNat zro) (inj2 TNat (var 0)) (inj1 TNat (var 0)))
    (inj2 TNat zro).
Proof.
  econstructor 2; [apply S_cse_inj1; constructor | constructor].
Qed.
