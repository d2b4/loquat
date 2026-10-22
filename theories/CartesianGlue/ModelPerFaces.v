(** Faces of Glue types on either side of an equality of types in
    C2's model (Model.v), and the form of the properties that
    ModelPer.v proves by induction on size, with the cases of a face on
    the left and on the right.

    Source: Written here, following C1c's ModelPer.v (CartesianPiSigma),
    whose [core] this file states, and through it Huber, Canonicity for
    Cubical Type Theory, arXiv 1607.04156v2, §3 (Lemma 3.8, p. 10). A
    face of a Glue type is read on the left first ([teqn]); this file
    shows that it may be read on the right of any type
    ([teq_face_r_any]), and that transitivity into types without faces
    gives transitivity into any type ([trans_lift]), and what [core]
    at every instance gives after every substitution of dimensions
    ([kcore]), as the domain of a Π type asks.

    System: CartesianGlue. Layer: semantic metatheory.
    Dependencies: CartesianGlue.ModelExpand, CartesianInterval.Decision,
    CartesianInterval.InstanceLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Decision InstanceLaws.
From Loquat.CartesianGlue Require Export ModelExpand.
Import ListNotations.

(** * Faces on either side *)

Lemma face_some A T f B :
  face A = Some (T, f, B) -> exists a, A = TGlue a T f B /\ sat dvar a.
Proof.
  destruct A as [| | | | a T' f' B']; cbn [face]; try discriminate.
  destruct (Decision.decide [] a) eqn:E; [| discriminate].
  intros H; injection H as -> -> ->; exists a; split; [reflexivity |].
  exact (proj1 (InstanceLaws.decide_nil a) E).
Qed.

Lemma face_none_glue a T f B : face (TGlue a T f B) = None -> ~ sat dvar a.
Proof. intros H Ha; rewrite (face_glue _ _ _ _ Ha) in H; discriminate. Qed.

(** A face on the right of any type. *)
Lemma teq_face_r_any a' T' f' B' : sat dvar a' -> forall A,
  teq A (TGlue a' T' f' B') <-> teq B' B' /\ sty (equiv T' B') f' f' /\ teq A T'.
Proof.
  intros Ha' A; induction A as [A IH] using ty_msize_ind.
  destruct (face A) as [[[T f] B] |] eqn:EA; [| exact (teq_face_r _ _ _ _ _ EA Ha')].
  destruct (face_some _ _ _ _ EA) as (a & -> & Ha).
  rewrite !(teq_face_l _ _ _ _ _ Ha), (IH T) by size_le; tauto.
Qed.

(** * Symmetry and transitivity *)

Definition sty_per (A : ty) : Prop :=
  (forall t t', sty A t t' -> sty A t' t) /\
  (forall t t' t'', sty A t t' -> sty A t' t'' -> sty A t t'').

(** What an equality of types gives, proved by induction on size. *)
Definition core_at (A A' : ty) : Prop :=
  (forall t t', sty A t t' <-> sty A' t t') /\ teq A' A /\
  (forall A'', teq A' A'' -> teq A A'') /\ sty_per A.

Definition core (A : ty) : Prop := forall A', teq A A' -> core_at A A'.

Lemma sty_refl_l A t t' : sty_per A -> sty A t t' -> sty A t t.
Proof. intros [Hs Ht] H; exact (Ht _ _ _ H (Hs _ _ H)). Qed.

Lemma sty_refl_r A t t' : sty_per A -> sty A t t' -> sty A t' t'.
Proof. intros [Hs Ht] H; exact (Ht _ _ _ (Hs _ _ H) H). Qed.

(** Relatedness to an endpoint, across equal types. *)
Lemma rel_end A A' a a' x :
  (forall t t', sty A t t' <-> sty A' t t') -> sty_per A -> sty A a a' ->
  sty A x a <-> sty A' x a'.
Proof.
  intros E [Hs Ht] Ha; rewrite <- E; split; intros H; [exact (Ht _ _ _ H Ha) |].
  exact (Ht _ _ _ H (Hs _ _ Ha)).
Qed.

(** Transitivity into types without faces gives transitivity into
    any type. *)
Lemma trans_lift A A' :
  (forall A'', face A'' = None -> teq A' A'' -> teq A A'') ->
  forall A'', teq A' A'' -> teq A A''.
Proof.
  intros H A''; induction A'' as [A'' IH] using ty_msize_ind; intros HA.
  destruct (face A'') as [[[T f] B] |] eqn:E; [| exact (H _ E HA)].
  destruct (face_some _ _ _ _ E) as (a & -> & Ha).
  rewrite (teq_face_r_any _ _ _ _ Ha) in HA |- *.
  destruct HA as (HB & Hf & HT); split; [exact HB | split; [exact Hf |]].
  apply IH; [size_le | exact HT].
Qed.

(** A face on the left, and on the right. *)
Lemma core_face a T f B : sat dvar a -> core T -> core (TGlue a T f B).
Proof.
  intros Ha IT A' HA; rewrite (teq_face_l _ _ _ _ _ Ha) in HA.
  destruct HA as (HB & Hf & HT); destruct (IT _ HT) as (E & S & Tr & P).
  assert (EA : forall t t', sty (TGlue a T f B) t t' <-> sty T t t')
    by (intros t t'; apply sty_glue_face, Ha).
  split; [| split; [| split]].
  - intros t t'; rewrite EA; apply E.
  - apply teq_face_r_any; auto.
  - intros A'' H; apply teq_face_l; auto.
  - unfold sty_per in *; setoid_rewrite EA; exact P.
Qed.

Lemma core_at_face A a' T' f' B' :
  sat dvar a' -> teq A (TGlue a' T' f' B') -> (teq A T' -> core_at A T') ->
  core_at A (TGlue a' T' f' B').
Proof.
  intros Ha HA IT; rewrite (teq_face_r_any _ _ _ _ Ha) in HA.
  destruct HA as (HB & Hf & HT); destruct (IT HT) as (E & S & Tr & P).
  split; [| split; [| split]].
  - intros t t'; rewrite (sty_glue_face a' T' f' B' t t' Ha); apply E.
  - apply teq_face_l; auto.
  - intros A'' H; rewrite (teq_face_l _ _ _ _ _ Ha) in H; apply Tr, H.
  - exact P.
Qed.

(** * After every substitution of dimensions *)

Definition ksty_per (A : ty) : Prop :=
  (forall t t', ksty A t t' -> ksty A t' t) /\
  (forall t t' t'', ksty A t t' -> ksty A t' t'' -> ksty A t t'').

Lemma ksty_refl_l A t t' : ksty_per A -> ksty A t t' -> ksty A t t.
Proof. intros [Hs Ht] H; exact (Ht _ _ _ H (Hs _ _ H)). Qed.

Lemma ksty_refl_r A t t' : ksty_per A -> ksty A t t' -> ksty A t' t'.
Proof. intros [Hs Ht] H; exact (Ht _ _ _ (Hs _ _ H) H). Qed.

(** What [core] at every instance gives for [kteq] and [ksty], as the
    domain of a Π type asks. *)
Lemma kcore A A' :
  (forall sigma, core (ty_dsubst sigma A)) -> kteq A A' ->
  (forall t t', ksty A t t' <-> ksty A' t t') /\ kteq A' A /\
  (forall A'', kteq A' A'' -> kteq A A'') /\ ksty_per A.
Proof.
  intros IC HA; assert (C := fun sigma => IC sigma _ (HA sigma)).
  unfold ksty, kteq; split; [| split; [| split; [| split]]].
  - intros t t'; split; intros H sigma; apply (proj1 (C sigma)), H.
  - intros sigma; apply (C sigma).
  - intros A'' H sigma; apply (C sigma), H.
  - intros t t' H sigma; apply (C sigma), H.
  - intros t t' t'' H1 H2 sigma; exact (proj2 (proj2 (proj2 (proj2 (C sigma)))) _ _ _ (H1 sigma) (H2 sigma)).
Qed.
