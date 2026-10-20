(** Canonicity of the λ-calculus with a cost monad: every closed term
    of type [TBool] reduces to [tru] or to [fls], and executing a
    closed computation of type [TM n TBool] returns [tru] or [fls]
    after counting at most [n] steps.

    Source: Written here, following Pierce, Types and Programming
    Languages, first edition (2002): canonicity is derived from
    normalization (chapter 12) and the canonical-forms lemma (lemma
    9.3.4; chapter and lemma numbers cited from memory), as in
    `STLC/Canonicity.v`.

    System: Cost. Layer: semantic metatheory.
    Dependencies: Cost.Syntax, Cost.Typing, Cost.Safety, Cost.Bound,
    Cost.Determinism, Cost.Normalization, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.Cost Require Import
  Syntax Typing Safety Bound Determinism Normalization.
Import ListNotations.

(** * Pure terms *)

Theorem canonicity t :
  has_type [] t TBool -> steps t tru \/ steps t fls.
Proof.
  intros Ht. destruct (normalization _ _ Ht) as [v [Hs Hv]].
  pose proof (steps_preservation _ _ _ Hs Ht) as Hvt.
  destruct (canonical_bool _ Hvt Hv) as [-> | ->]; auto.
Qed.

(** * Computations *)

(** A closed computation of type [TM n A] returns a value of type [A]. *)
Lemma exec_typed t n A : has_type [] t (TM n A) ->
  exists k v, execs k t (ret v) /\ value v /\ k <= n /\ has_type [] v A.
Proof.
  intros Ht. destruct (exec_normalization _ _ _ Ht) as (k & v & He & Hv & Hk).
  destruct (cost_bound _ _ _ _ _ _ Ht He) as [_ Hr].
  apply ret_inv in Hr as (p & B & E & Hvt). injection E as _ <-.
  exists k, v. auto.
Qed.

Theorem exec_canonicity t n : has_type [] t (TM n TBool) ->
  exists k, k <= n /\ (execs k t (ret tru) \/ execs k t (ret fls)).
Proof.
  intros Ht. destruct (exec_typed _ _ _ Ht) as (k & v & He & Hv & Hk & Hvt).
  exists k. split; [exact Hk |].
  destruct (canonical_bool _ Hvt Hv) as [-> | ->]; auto.
Qed.

(** * Example *)

(** [two_ticks] returns a boolean within its bound of two. *)
Example two_ticks_canonical : exists k, k <= 2 /\
  (execs k two_ticks (ret tru) \/ execs k two_ticks (ret fls)).
Proof. exact (exec_canonicity _ _ two_ticks_typed). Qed.
