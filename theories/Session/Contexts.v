(** Facts about the contexts of classical processes: splitting is
    commutative and associative, and it commutes with updating an entry,
    adding an entry and dropping the first one. Every fact is pointwise,
    since contexts are functions.

    Source: Written here; the statements are those of
    `Linear/Contexts.v` for contexts that are total functions.

    System: Session. Layer: syntactic metatheory.
    Dependencies: Session.Syntax, Session.Typing, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith.
From Loquat.Session Require Import Syntax Typing.

(** [tail G] drops the entry of index 0; [merge G1 G2] joins two
    contexts with no endpoint in common. *)
Definition tail (G : ctx) : ctx := fun n => G (S n).

Definition merge (G1 G2 : ctx) : ctx :=
  fun x => match G1 x with Some T => Some T | None => G2 x end.

Lemma split_ext G G1 G2 K K1 K2 : split G G1 G2 ->
  (forall x, G x = K x) -> (forall x, G1 x = K1 x) ->
  (forall x, G2 x = K2 x) -> split K K1 K2.
Proof.
  intros Hs E E1 E2 x. rewrite <- E, <- E1, <- E2. apply Hs.
Qed.

Lemma split_comm G G1 G2 : split G G1 G2 -> split G G2 G1.
Proof. intros Hs x. destruct (Hs x); tauto. Qed.

Lemma split_some_l G G1 G2 x : split G G1 G2 -> G1 x <> None ->
  G x = G1 x /\ G2 x = None.
Proof. intros Hs H. destruct (Hs x) as [[] | []]; split; congruence. Qed.

Lemma split_empty_l G G1 G2 : split G G1 G2 -> empty G1 ->
  forall x, G x = G2 x.
Proof.
  intros Hs He x. specialize (He x). destruct (Hs x) as [[] | []]; congruence.
Qed.

Lemma split_upd_l G G1 G2 x a : split G G1 G2 -> G2 x = None ->
  split (upd G x a) (upd G1 x a) G2.
Proof.
  intros Hs H y. unfold upd. destruct (Nat.eqb_spec y x); subst; auto.
Qed.

Lemma split_scons_l G G1 G2 a : split G G1 G2 ->
  split (scons a G) (scons a G1) (scons None G2).
Proof. intros Hs [|x]; simpl; auto. Qed.

Lemma split_scons_r G G1 G2 a : split G G1 G2 ->
  split (scons a G) (scons None G1) (scons a G2).
Proof. intros Hs [|x]; simpl; auto. Qed.

Lemma split_tail G G1 G2 : split G G1 G2 ->
  split (tail G) (tail G1) (tail G2).
Proof. intros Hs x. apply Hs. Qed.

(** If [G1] is split further, its second part joins [G2]. *)
Lemma split_assoc G G1 G2 H1 H2 : split G G1 G2 -> split G1 H1 H2 ->
  split G H1 (merge H2 G2) /\ split (merge H2 G2) H2 G2.
Proof.
  intros Hs Hs1. unfold merge.
  split; intros x; specialize (Hs x); specialize (Hs1 x);
    destruct (H1 x), (H2 x), (G1 x), (G2 x), (G x); intuition congruence.
Qed.

Lemma upd_scons b G x a n : upd (scons b G) (S x) a n = scons b (upd G x a) n.
Proof. destruct n; reflexivity. Qed.

Lemma upd_0 G a n : upd G 0 a n = scons a (tail G) n.
Proof. destruct n; reflexivity. Qed.

Lemma scons_tail G n : G 0 = None -> G n = scons None (tail G) n.
Proof. destruct n; auto. Qed.
