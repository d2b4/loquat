(** Systems all of whose branches have one head, which are the side
    conditions of a neutral composition: their renaming, and deciding
    them.

    Source: Written here, following C4's ConstSystems.v
    (CartesianUniverses), whose side conditions these are, over C5's
    terms, with those of the composition's equations at [nat], the sums
    and the identity types of [Typing.v].

    System: CartesianTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require Export Presupposition.

(** * Systems whose branches have one head *)

Definition is_bool (c : tm) : Prop := c = ttrue \/ c = tfalse.

Definition is_succ (t : tm) : Prop := exists u, t = tsucc u.
Definition is_inl (t : tm) : Prop := exists u, t = tinl u.
Definition is_inr (t : tm) : Prop := exists u, t = tinr u.
Definition is_idpair (t : tm) : Prop := exists a p, t = idpair a p.

(** [sys_all P T]: each branch of the system [T] satisfies [P], or is
    [abort]. *)
Fixpoint sys_all (P : tm -> Prop) (T : tm) : Prop :=
  match T with
  | abort => True
  | tsplit _ n _ T' => (P n \/ n = abort) /\ sys_all P T'
  | _ => False
  end.

(** [sys_const c T]: each branch of the system [T] is [c], or [abort]. *)
Definition sys_const (c T : tm) : Prop := sys_all (fun n => n = c) T.

(** * Renaming *)

Lemma sys_all_ren xi P Q T :
  (forall n, P (tm_ren xi n) -> Q n) -> sys_all P (tm_ren xi T) -> sys_all Q T.
Proof.
  intros H; induction T; cbn; try easy.
  intros [Hn HT]; split; [| auto].
  destruct Hn as [Hn | Hn]; [left; auto | right].
  match goal with |- ?n = _ => destruct n end; cbn in Hn; congruence.
Qed.

Lemma is_bool_ren xi b : is_bool (tm_ren xi b) -> tm_ren xi b = b /\ is_bool b.
Proof. destruct b; cbn; intros [H | H]; try discriminate; unfold is_bool; auto. Qed.

Lemma tm_ren_ttrue xi n : tm_ren xi n = ttrue -> n = ttrue.
Proof. destruct n; cbn; congruence. Qed.

Lemma tm_ren_tfalse xi n : tm_ren xi n = tfalse -> n = tfalse.
Proof. destruct n; cbn; congruence. Qed.

Lemma tm_ren_tzero xi n : tm_ren xi n = tzero -> n = tzero.
Proof. destruct n; cbn; congruence. Qed.

Lemma sys_const_ren xi c T :
  is_bool c -> sys_const c (tm_ren xi T) -> sys_const c T.
Proof.
  intros [-> | ->]; apply sys_all_ren.
  - apply tm_ren_ttrue.
  - apply tm_ren_tfalse.
Qed.

Lemma sys_const_zero_ren xi T : sys_const tzero (tm_ren xi T) -> sys_const tzero T.
Proof. apply sys_all_ren, tm_ren_tzero. Qed.

Lemma is_succ_ren xi n : is_succ (tm_ren xi n) -> is_succ n.
Proof. destruct n; cbn; intros [u H]; try discriminate; eexists; reflexivity. Qed.

Lemma is_inl_ren xi n : is_inl (tm_ren xi n) -> is_inl n.
Proof. destruct n; cbn; intros [u H]; try discriminate; eexists; reflexivity. Qed.

Lemma is_inr_ren xi n : is_inr (tm_ren xi n) -> is_inr n.
Proof. destruct n; cbn; intros [u H]; try discriminate; eexists; reflexivity. Qed.

Lemma is_idpair_ren xi n : is_idpair (tm_ren xi n) -> is_idpair n.
Proof. destruct n; cbn; intros [a [p H]]; try discriminate; do 2 eexists; reflexivity. Qed.

(** * Deciding the side conditions of a neutral [com] *)

Lemma sys_all_dec P T :
  (forall n, {P n} + {~ P n}) -> {sys_all P T} + {~ sys_all P T}.
Proof.
  intros HP; induction T; cbn; try (now left); try (now right).
  destruct IHT2 as [H | H]; [| right; intros [_ H']; contradiction].
  assert (Hn : {P T1 \/ T1 = abort} + {~ (P T1 \/ T1 = abort)}).
  { destruct (HP T1) as [Hp | Hp]; [now left; left |].
    destruct T1; try (now left; right); right; intros [H' | H']; congruence. }
  destruct Hn as [Hn | Hn]; [now left | right; intros [Hn' _]; contradiction].
Qed.

Lemma sys_const_dec c T :
  (forall n, {n = c} + {n <> c}) -> {sys_const c T} + {~ sys_const c T}.
Proof. apply sys_all_dec. Qed.

Lemma tm_eq_true_dec n : {n = ttrue} + {n <> ttrue}.
Proof. destruct n; (now left) || (now right). Qed.

Lemma tm_eq_false_dec n : {n = tfalse} + {n <> tfalse}.
Proof. destruct n; (now left) || (now right). Qed.

Lemma tm_eq_zero_dec n : {n = tzero} + {n <> tzero}.
Proof. destruct n; (now left) || (now right). Qed.

Lemma is_bool_dec c : {is_bool c} + {~ is_bool c}.
Proof.
  unfold is_bool; destruct c; try (now left; left); try (now left; right);
    right; intros [H | H]; discriminate.
Qed.

Lemma is_succ_dec n : {is_succ n} + {~ is_succ n}.
Proof.
  destruct n; first [left; eexists; reflexivity | right; intros [? H]; discriminate].
Qed.

Lemma is_inl_dec n : {is_inl n} + {~ is_inl n}.
Proof.
  destruct n; first [left; eexists; reflexivity | right; intros [? H]; discriminate].
Qed.

Lemma is_inr_dec n : {is_inr n} + {~ is_inr n}.
Proof.
  destruct n; first [left; eexists; reflexivity | right; intros [? H]; discriminate].
Qed.

Lemma is_idpair_dec n : {is_idpair n} + {~ is_idpair n}.
Proof.
  destruct n; first [left; do 2 eexists; reflexivity | right; intros (? & ? & H); discriminate].
Qed.
