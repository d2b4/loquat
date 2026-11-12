(** The cost bound of the λ-calculus with a cost monad: executing a
    computation of type [TM n A] counts at most [n] steps in all, and
    what remains has type [TM (n - k) A] after [k] have been counted.

    Source: Written here, following the soundness of the time
    annotations of Danielsson (Lightweight Semiformal Time Complexity
    Analysis for Purely Functional Data Structures, POPL 2008, author's
    version, §9.3, p. 8): the annotation of a computation bounds the
    cost of its evaluation. §9.3's cost is the number of reductions of
    a call-by-need big-step semantics with a heap, a tick standing at
    the start of every run-time clause by convention (§5, p. 3), and
    its bound is amortised: the reductions to weak head normal form,
    plus the heap's gain in credit, are at most [time τ], the sum of
    the annotations of the [Thunk]s nested at the head of the type [τ]
    (§3, p. 3). Here the cost is the number of [tick]s executed, pure
    reduction being free and call-by-value, with no heap and no
    credit; the bound is the outer grade [n] alone, since execution
    stops at [ret v]; and it holds after every step, what remains
    having type [TM (n - k) A].

    System: Cost. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.Cost Require Import Syntax Typing Safety.
Import ListNotations.

(** * The bound *)

Theorem cost_bound G t t' k n A :
  has_type G t (TM n A) -> execs k t t' ->
  k <= n /\ has_type G t' (TM (n - k) A).
Proof.
  intros Ht Hs. revert n Ht.
  induction Hs as [t | k k' t t' t'' He Hs IH]; intros n Ht.
  - rewrite Nat.sub_0_r. auto with arith.
  - destruct (exec_preservation _ _ _ _ _ _ Ht He) as [Hk Ht'].
    destruct (IH _ Ht') as [Hk' Ht''].
    split; [lia |]. replace (n - (k + k')) with (n - k - k') by lia.
    exact Ht''.
Qed.

(** In particular, a computation that returns has counted at most its
    bound. *)
Corollary cost_bound_ret G t v k n A :
  has_type G t (TM n A) -> execs k t (ret v) -> k <= n.
Proof. intros Ht Hs. exact (proj1 (cost_bound _ _ _ _ _ _ Ht Hs)). Qed.

(** * Example *)

(** The bound of [two_ticks] is exact: one branch counts two steps. *)
Example two_ticks_bound : forall k t',
  execs k two_ticks t' -> k <= 2.
Proof.
  intros k t' Hs. exact (proj1 (cost_bound _ _ _ _ _ _ two_ticks_typed Hs)).
Qed.
