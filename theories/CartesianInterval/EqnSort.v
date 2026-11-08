(** A strict total order on equations of dimension terms, and sorting
    without repeats, whose result depends only on the members of the
    list sorted.

    Source: Written here, for the canonical faces of a cofibration
    (Faces.v), by StrictSort.v's sorting.

    System: CartesianInterval. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Bool PeanoNat Lia Sorted.
From Loquat.CartesianInterval Require Export Normal.
From Loquat.CartesianInterval Require StrictSort.
Import ListNotations.

(** * An order on equations *)

Definition dcode (r : dim) : nat :=
  match r with d0 => 0 | d1 => 1 | dvar n => S (S n) end.

Lemma dcode_inj r s : dcode r = dcode s -> r = s.
Proof. destruct r, s; simpl; intros H; congruence. Qed.

(** Lexicographic on the codes of the two sides. *)
Definition elt (e e' : eqn) : Prop :=
  dcode (fst e) < dcode (fst e') \/
  (dcode (fst e) = dcode (fst e') /\ dcode (snd e) < dcode (snd e')).

Definition eltb (e e' : eqn) : bool :=
  (dcode (fst e) <? dcode (fst e')) ||
  ((dcode (fst e) =? dcode (fst e')) && (dcode (snd e) <? dcode (snd e'))).

Lemma eltb_spec e e' : eltb e e' = true <-> elt e e'.
Proof.
  unfold eltb, elt; rewrite orb_true_iff, andb_true_iff, Nat.ltb_lt, Nat.eqb_eq, Nat.ltb_lt.
  reflexivity.
Qed.

Lemma elt_irrefl e : ~ elt e e.
Proof. unfold elt; lia. Qed.

Lemma elt_trans e1 e2 e3 : elt e1 e2 -> elt e2 e3 -> elt e1 e3.
Proof. unfold elt; lia. Qed.

Lemma elt_total e e' : elt e e' \/ e = e' \/ elt e' e.
Proof.
  destruct e as [r s], e' as [r' s']; unfold elt; simpl.
  destruct (Nat.lt_trichotomy (dcode r) (dcode r')) as [H | [H | H]]; [auto | | auto].
  destruct (Nat.lt_trichotomy (dcode s) (dcode s')) as [H' | [H' | H']]; [auto | | auto].
  right; left; now rewrite (dcode_inj _ _ H), (dcode_inj _ _ H').
Qed.

(** * Sorting without repeats *)

Definition sort (l : list eqn) : list eqn := StrictSort.ssort eltb l.

Lemma sort_in l x : In x (sort l) <-> In x l.
Proof. exact (StrictSort.ssort_in elt eltb eltb_spec elt_total l x). Qed.

Lemma sort_sorted l : StronglySorted elt (sort l).
Proof. exact (StrictSort.ssort_sorted elt eltb eltb_spec elt_trans elt_total l). Qed.

(** Sorted lists with the same members are equal. *)
Lemma sorted_unique l l' :
  StronglySorted elt l -> StronglySorted elt l' ->
  (forall x, In x l <-> In x l') -> l = l'.
Proof. exact (StrictSort.ssorted_unique elt elt_irrefl elt_trans l l'). Qed.
