(** The cost bound of amortized resource analysis: every reduction
    sequence of a closed well-typed term costs at most its bound, so a
    call costs at most the potential of its argument plus the
    function's constant.

    Source: Written here, following the soundness theorem of Hofmann and
    Jost (Static Prediction of Heap Space Usage for First-Order
    Functional Programs, POPL 2003, cited from memory, without locator)
    in the form of Theorem 1 of Hoffmann, Aehlig and Hofmann
    (Multivariate Amortized Resource Analysis, POPL 2011, preprint of
    2010-11-08, §6, p. 10), stated for every finite reduction sequence,
    so that it also bounds the cost of a prefix of a diverging run.
    Theorem 1 is stated for a big-step evaluation to a value, and
    bounds both the high-water mark of the resources used, by the
    initial potential, and their net use, by the initial potential less
    the result's; here costs are only paid, never returned, so the two
    coincide: a run costs at most the bound, and what is left of the
    bound types the term it reaches.

    System: AARA. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.AARA Require Import Syntax Typing Safety.
Import ListNotations.

Section Bound.
Variable sig : nat -> fdecl.
Local Notation has_type := (has_type sig).
Local Notation steps := (steps sig).

Theorem cost_bound t t' A q n : sig_ok sig ->
  has_type [] t A q -> steps n t t' -> n <= q /\ has_type [] t' A (q - n).
Proof.
  intros Hsig Ht Hs. revert q Ht.
  induction Hs as [t | n m t t' t'' Hs1 Hs IH]; intros q Ht.
  - rewrite Nat.sub_0_r. auto with arith.
  - destruct (preservation _ _ _ _ _ _ Hsig Ht Hs1) as [Hn Ht'].
    destruct (IH _ Ht') as [Hm Ht''].
    split; [lia |]. replace (q - (n + m)) with (q - n - m) by lia.
    exact Ht''.
Qed.

(** A call costs at most the potential of its argument, the typing cost
    of the value, plus the function's constant. *)
Corollary call_bound f v c t' n : sig_ok sig ->
  value v -> has_type [] v (fdom (sig f)) c -> steps n (call f v) t' ->
  n <= c + fcost (sig f).
Proof.
  intros Hsig _ Hv Hs.
  exact (proj1 (cost_bound _ _ _ _ _ Hsig (T_call _ _ _ _ _ Hv) Hs)).
Qed.

End Bound.

(** * Example *)

(** A list of two units carries two units of potential at [TList 1
    TUnit], so [walk] costs at most two on it. *)
Example two_units_typed : has_type walk_sig [] two_units (TList 1 TUnit) 2.
Proof.
  unfold two_units. apply (T_cons _ _ [] [] 1 TUnit _ _ 0 1);
    [constructor | constructor |].
  apply (T_cons _ _ [] [] 1 TUnit _ _ 0 0); constructor.
Qed.

Example walk_bound n t' : steps walk_sig n (call 0 two_units) t' -> n <= 2.
Proof.
  intros Hs. refine (call_bound walk_sig 0 two_units 2 t' n walk_sig_ok _
    two_units_typed Hs). repeat constructor.
Qed.
