(** Sorting without repeats by a strict total order, whose result
    depends only on the members of the list sorted.

    Source: Written here, stated first in EqnSort.v for the canonical
    faces of a cofibration, and made generic for the canonical clauses
    of C1a-Conj (CartesianInterval_Conj's Faces.v).

    System: CartesianInterval. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Bool Sorted.
Import ListNotations.

Section Sort.

Context {A : Type} (lt : A -> A -> Prop) (ltb : A -> A -> bool)
  (ltb_spec : forall x y, ltb x y = true <-> lt x y)
  (lt_irrefl : forall x, ~ lt x x)
  (lt_trans : forall x y z, lt x y -> lt y z -> lt x z)
  (lt_total : forall x y, lt x y \/ x = y \/ lt y x).

Fixpoint sinsert (e : A) (l : list A) : list A :=
  match l with
  | [] => [e]
  | x :: l' => if ltb e x then e :: l else if ltb x e then x :: sinsert e l' else l
  end.

Lemma sinsert_in e l x : In x (sinsert e l) <-> e = x \/ In x l.
Proof.
  induction l as [| y l IH]; simpl; [tauto |].
  destruct (ltb e y) eqn:E1; [simpl; tauto |].
  destruct (ltb y e) eqn:E2; simpl; [rewrite IH; tauto |].
  assert (e = y) as <-; [| tauto].
  destruct (lt_total e y) as [H | [H | H]]; [| exact H |];
    apply ltb_spec in H; congruence.
Qed.

Lemma sinsert_sorted e l : StronglySorted lt l -> StronglySorted lt (sinsert e l).
Proof.
  induction 1 as [| y l Hl IH Hy]; simpl; [repeat constructor |].
  destruct (ltb e y) eqn:E1.
  - apply ltb_spec in E1; constructor; [constructor; assumption |].
    constructor; [exact E1 |]; eapply Forall_impl; [| exact Hy].
    intros x; apply lt_trans, E1.
  - destruct (ltb y e) eqn:E2; [| constructor; assumption].
    apply ltb_spec in E2; constructor; [exact IH |].
    apply Forall_forall; intros x Hx; apply sinsert_in in Hx as [<- | Hx]; [exact E2 |].
    exact (proj1 (Forall_forall _ _) Hy x Hx).
Qed.

Definition ssort (l : list A) : list A := fold_right sinsert [] l.

Lemma ssort_in l x : In x (ssort l) <-> In x l.
Proof. induction l as [| y l IH]; simpl; [tauto | now rewrite sinsert_in, IH]. Qed.

Lemma ssort_sorted l : StronglySorted lt (ssort l).
Proof. induction l; simpl; [constructor | now apply sinsert_sorted]. Qed.

(** Sorted lists with the same members are equal. *)
Lemma ssorted_unique l l' :
  StronglySorted lt l -> StronglySorted lt l' ->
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
        destruct (lt_irrefl x); eapply lt_trans; eassumption. }
      subst y; f_equal; apply IH; [exact Hl' |]; intros z; split; intros Hz.
      * destruct (proj1 (Hin z) (or_intror Hz)) as [-> | Hz']; [| exact Hz'].
        destruct (lt_irrefl z); exact (proj1 (Forall_forall _ _) Hx z Hz).
      * destruct (proj2 (Hin z) (or_intror Hz)) as [-> | Hz']; [| exact Hz'].
        destruct (lt_irrefl z); exact (proj1 (Forall_forall _ _) Hy z Hz).
Qed.

End Sort.
