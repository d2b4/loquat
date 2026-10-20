(** A strict total order on equations of dimension terms, and sorting
    without repeats, whose result depends only on the members of the
    list sorted.

    Source: Written here, for the canonical faces of a cofibration
    (Faces.v).

    System: CartesianInterval. Layer: algorithms.
    Dependencies: CartesianInterval.Normal, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool PeanoNat Lia Sorted.
From Loquat.CartesianInterval Require Export Normal.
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

Fixpoint insert (e : eqn) (l : list eqn) : list eqn :=
  match l with
  | [] => [e]
  | x :: l' => if eltb e x then e :: l else if eltb x e then x :: insert e l' else l
  end.

Lemma insert_in e l x : In x (insert e l) <-> e = x \/ In x l.
Proof.
  induction l as [| y l IH]; simpl; [tauto |].
  destruct (eltb e y) eqn:E1; [simpl; tauto |].
  destruct (eltb y e) eqn:E2; simpl; [rewrite IH; tauto |].
  assert (e = y) as <-; [| tauto].
  destruct (elt_total e y) as [H | [H | H]]; [| exact H |];
    apply eltb_spec in H; congruence.
Qed.

Lemma insert_sorted e l : StronglySorted elt l -> StronglySorted elt (insert e l).
Proof.
  induction 1 as [| y l Hl IH Hy]; simpl; [repeat constructor |].
  destruct (eltb e y) eqn:E1.
  - apply eltb_spec in E1; constructor; [constructor; assumption |].
    constructor; [exact E1 |]; eapply Forall_impl; [| exact Hy].
    intros x; apply elt_trans, E1.
  - destruct (eltb y e) eqn:E2; [| constructor; assumption].
    apply eltb_spec in E2; constructor; [exact IH |].
    apply Forall_forall; intros x Hx; apply insert_in in Hx as [<- | Hx]; [exact E2 |].
    exact (proj1 (Forall_forall _ _) Hy x Hx).
Qed.

Definition sort (l : list eqn) : list eqn := fold_right insert [] l.

Lemma sort_in l x : In x (sort l) <-> In x l.
Proof. induction l as [| y l IH]; simpl; [tauto | now rewrite insert_in, IH]. Qed.

Lemma sort_sorted l : StronglySorted elt (sort l).
Proof. induction l; simpl; [constructor | now apply insert_sorted]. Qed.

(** Sorted lists with the same members are equal. *)
Lemma sorted_unique l l' :
  StronglySorted elt l -> StronglySorted elt l' ->
  (forall x, In x l <-> In x l') -> l = l'.
Proof.
  intros H; revert l'; induction H as [| x l Hl IH Hx]; intros l' H' Hin.
  - destruct l' as [| y l']; [reflexivity |].
    destruct (proj2 (Hin y) (or_introl eq_refl)).
  - destruct H' as [| y l' Hl' Hy].
    + destruct (proj1 (Hin x) (or_introl eq_refl)).
    + assert (Exy : x = y).
      { destruct (proj1 (Hin x) (or_introl eq_refl)) as [| Hx']; [congruence |].
        destruct (proj2 (Hin y) (or_introl eq_refl)) as [| Hy']; [congruence |].
        pose proof (proj1 (Forall_forall _ _) Hx y Hy');
          pose proof (proj1 (Forall_forall _ _) Hy x Hx').
        destruct (elt_irrefl x); eapply elt_trans; eassumption. }
      subst y; f_equal; apply IH; [exact Hl' |]; intros z; split; intros Hz.
      * destruct (proj1 (Hin z) (or_intror Hz)) as [-> | Hz']; [| exact Hz'].
        destruct (elt_irrefl z); exact (proj1 (Forall_forall _ _) Hx z Hz).
      * destruct (proj2 (Hin z) (or_intror Hz)) as [-> | Hz']; [| exact Hz'].
        destruct (elt_irrefl z); exact (proj1 (Forall_forall _ _) Hy z Hz).
Qed.

