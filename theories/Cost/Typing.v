(** Typing, pure reduction and the execution of computations in the
    λ-calculus with a cost monad. Execution steps are labelled with the
    number of steps they count: one for a [tick], none otherwise.

    Source: Written here, following the metalanguage of computational
    types of Moggi (Notions of Computation and Monads, Information and
    Computation 93(1), 1991, author's version, §3.1, Definition 3.7 and
    Tables 8 to 11, pp. 18–21), the annotated monad and its typing of
    Danielsson (Lightweight Semiformal Time Complexity Analysis for
    Purely Functional Data Structures, POPL 2008, author's version, §3,
    p. 3, and §6, p. 4), where a computation's annotation bounds the
    ticks it takes and may be weakened, and the call-by-value dynamics
    of Pierce, Types and Programming Languages, first edition (2002),
    chapter 9 (cited from memory). [T_ret] and [T_bind] are the rules
    of [[e]_T] and [let_T] in Moggi's Table 9 and the types of [return]
    and [>>=] in Danielsson's §3, graded; Moggi's equations (Tables 10
    and 11) are not stated, the dynamics being reduction instead.
    [T_sub] weakens a bound by any amount at no cost, where Danielsson's
    §6 weakens with [wait], which takes [Thunk m a] to
    [Thunk (1 + n + m) a], at least one more.

    System: Cost. Layer: specification.

    License: MIT. *)

From Stdlib Require Import List Arith.
From Loquat.Cost Require Import Syntax.
Import ListNotations.

(** * Typing *)

Definition ctx := list ty.

(** [T_sub] lets a computation be given any larger bound. *)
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
| T_ite A c t e :
    has_type G c TBool ->
    has_type G t A ->
    has_type G e A ->
    has_type G (ite c t e) A
| T_ret A t :
    has_type G t A ->
    has_type G (ret t) (TM 0 A)
| T_bind m n A B t u :
    has_type G t (TM m A) ->
    has_type (A :: G) u (TM n B) ->
    has_type G (bind A t u) (TM (m + n) B)
| T_tick n A t :
    has_type G t (TM n A) ->
    has_type G (tick t) (TM (S n) A)
| T_sub m n A t :
    has_type G t (TM m A) ->
    m <= n ->
    has_type G t (TM n A).

(** * Values and pure reduction *)

(** A computation [bind A t u] or [tick t] is a value: it is suspended
    until it is executed. *)
Inductive value : tm -> Prop :=
| v_lam A t : value (lam A t)
| v_tru : value tru
| v_fls : value fls
| v_ret v : value v -> value (ret v)
| v_bind A t u : value (bind A t u)
| v_tick t : value (tick t).

Inductive step : tm -> tm -> Prop :=
| S_beta A t v :
    value v -> step (app (lam A t) v) (subst1 v t)
| S_app1 t t' u :
    step t t' -> step (app t u) (app t' u)
| S_app2 v u u' :
    value v -> step u u' -> step (app v u) (app v u')
| S_ite_tru t e :
    step (ite tru t e) t
| S_ite_fls t e :
    step (ite fls t e) e
| S_ite c c' t e :
    step c c' -> step (ite c t e) (ite c' t e)
| S_ret t t' :
    step t t' -> step (ret t) (ret t').

(** * Execution *)

(** [exec k c c']: executing [c] one step counts [k] steps and leaves
    [c']. A computation is first reduced to a value, then run. *)
Inductive exec : nat -> tm -> tm -> Prop :=
| E_pure t t' :
    step t t' -> exec 0 t t'
| E_bind_ret v A u :
    value v -> exec 0 (bind A (ret v) u) (subst1 v u)
| E_bind k A t t' u :
    exec k t t' -> exec k (bind A t u) (bind A t' u)
| E_tick t :
    exec 1 (tick t) t.

(** [execs k c c']: executing [c] some steps counts [k] in all. *)
Inductive execs : nat -> tm -> tm -> Prop :=
| execs_refl t : execs 0 t t
| execs_step k k' t t' t'' :
    exec k t t' -> execs k' t' t'' -> execs (k + k') t t''.

(** * Examples *)

(** Count one step, and then one more on one branch. *)
Definition two_ticks : tm :=
  bind TBool (tick (ret tru)) (ite (var 0) (tick (ret fls)) (ret tru)).

Example two_ticks_typed : has_type [] two_ticks (TM 2 TBool).
Proof.
  apply (T_bind [] 1 1 TBool).
  - repeat constructor.
  - constructor; [repeat constructor | repeat constructor |].
    eapply T_sub; [repeat constructor | auto].
Qed.

Example two_ticks_execs : execs 2 two_ticks (ret fls).
Proof.
  eapply (execs_step 1 1); [apply E_bind, E_tick |].
  eapply (execs_step 0 1); [apply E_bind_ret; constructor | cbn].
  eapply (execs_step 0 1); [apply E_pure, S_ite_tru |].
  eapply (execs_step 1 0); [apply E_tick | constructor].
Qed.
