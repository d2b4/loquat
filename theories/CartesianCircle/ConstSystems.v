(** Systems all of whose branches are one constant, which are the side
    conditions of a neutral composition: their renaming, and deciding
    them.

    Source: Written here, following C2's ConstSystems.v (CartesianGlue),
    whose side conditions these are, over C3's terms.

    System: CartesianCircle. Layer: semantic metatheory.
    Dependencies: CartesianCircle.Injectivity, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export Injectivity.

(** * Systems all of whose branches are one constant *)

Definition is_bool (c : tm) : Prop := c = ttrue \/ c = tfalse.

(** [sys_const c T]: each branch of the system [T] is [c], or [abort]. *)
Fixpoint sys_const (c T : tm) : Prop :=
  match T with
  | abort => True
  | tsplit _ n _ T' => (n = c \/ n = abort) /\ sys_const c T'
  | _ => False
  end.

(** * Renaming *)

Lemma is_bool_ren xi b : is_bool (tm_ren xi b) -> tm_ren xi b = b /\ is_bool b.
Proof. destruct b; cbn; intros [H | H]; try discriminate; unfold is_bool; auto. Qed.

Lemma sys_const_ren xi c T :
  is_bool c -> sys_const c (tm_ren xi T) -> sys_const c T.
Proof.
  intros Hc; induction T; cbn; try easy.
  intros [Hn HT]; split; [| auto].
  match goal with |- ?n = c \/ _ => destruct Hn as [Hn | Hn]; [left | right] end.
  - destruct Hc as [-> | ->]; match goal with |- ?n = _ => destruct n end;
      cbn in Hn; congruence.
  - match goal with |- ?n = _ => destruct n end; cbn in Hn; congruence.
Qed.

(** * Deciding the side conditions of a neutral [com] *)

Lemma sys_const_dec c T :
  (forall n, {n = c} + {n <> c}) -> {sys_const c T} + {~ sys_const c T}.
Proof.
  intros Hc; induction T as [| | | | | | | | | | | | | a n _ b T' IHT | | | | |]; cbn;
    try (now left); try (now right).
  destruct IHT as [H | H]; [| right; intros [_ H']; contradiction].
  assert (Hn : {n = c \/ n = abort} + {~ (n = c \/ n = abort)}).
  { destruct (Hc n) as [-> | Hnc]; [now left; left |].
    destruct n; try (now left; right); right; intros [H' | H']; congruence. }
  destruct Hn as [Hn | Hn]; [now left | right; intros [Hn' _]; contradiction].
Qed.

Lemma tm_eq_true_dec n : {n = ttrue} + {n <> ttrue}.
Proof. destruct n; (now left) || (now right). Qed.

Lemma tm_eq_false_dec n : {n = tfalse} + {n <> tfalse}.
Proof. destruct n; (now left) || (now right). Qed.

Lemma is_bool_dec c : {is_bool c} + {~ is_bool c}.
Proof.
  unfold is_bool; destruct c; try (now left; left); try (now left; right);
    right; intros [H | H]; discriminate.
Qed.

