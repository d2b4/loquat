(** Distances for the metric preservation of Fuzz: the distance between
    two rationals bounded by a sensitivity, and the weighted sum of a
    sensitivity vector against a vector of distances, which bounds how
    far apart a term's two instances may be. NumFuzz's error soundness
    uses the weighted sums too, with two identities of grades here.

    Source: Written here, following the metric [|x − y|] on the reals
    (§2.1, p. 2) and the dot product [γ · Γ] of a distance vector and a
    context in the metric preservation theorem (§6.2, Theorem 6.4,
    p. 11) of Reed and Pierce (Distance Makes the Types Grow Stronger,
    ICFP 2010, author's copy), with rationals in place of reals.

    System: Fuzz. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import QArith Qabs Qcanon Arith Lia.
From Loquat.LibGrades Require Grades.
From Loquat.Fuzz Require Import Grade Sensitivity.

(** * Distances between rationals *)

(** [qdist_le x r]: [|x| <= r], where every distance is below infinity. *)
Definition qdist_le (x : Q) (r : grade) : Prop :=
  match r with
  | fin a => (Qabs x <= this (nval a))%Q
  | inf => True
  end.

Lemma qdist_le_mono x r s : qdist_le x r -> gle r s -> qdist_le x s.
Proof.
  destruct r, s; unfold qdist_le, gle; try tauto.
  intros H1 H2. eapply Qle_trans; eauto.
Qed.

Lemma qdist_le_refl a r : qdist_le (a - a) r.
Proof.
  destruct r as [b|]; unfold qdist_le; [| exact I].
  assert (E : (a - a == 0)%Q) by ring. rewrite E. apply (nnq_ge0 b).
Qed.

Lemma qdist_le_add a1 a2 b1 b2 r s :
  qdist_le (a1 - a2) r -> qdist_le (b1 - b2) s ->
  qdist_le ((a1 + b1) - (a2 + b2)) (gadd r s).
Proof.
  destruct r as [c|], s as [d|]; unfold qdist_le, gadd; try tauto.
  intros H1 H2.
  change (Qabs ((a1 + b1) - (a2 + b2)) <=
          Qred (this (nval c) + this (nval d)))%Q.
  rewrite Qred_correct.
  assert (E : ((a1 + b1) - (a2 + b2) == (a1 - a2) + (b1 - b2))%Q) by ring.
  rewrite E. eapply Qle_trans; [apply Qabs_triangle |].
  now apply Qplus_le_compat.
Qed.

(** * Weighted sums *)

(** [dot n g d] sums [g x * d x] over the first [n] indices. *)
Fixpoint dot (n : nat) (g d : vec) : grade :=
  match n with
  | O => gzero
  | S n => gadd (gmul (g O) (d O)) (dot n (vtail g) (vtail d))
  end.

Lemma dot_cons n r g s d :
  dot (S n) (vcons r g) (vcons s d) = gadd (gmul r s) (dot n g d).
Proof. reflexivity. Qed.

Lemma dot_ext n : forall g g' d,
  (forall y, g y = g' y) -> dot n g d = dot n g' d.
Proof.
  induction n as [|n IH]; intros g g' d H; cbn [dot]; [reflexivity |].
  rewrite H. f_equal. apply IH. intros y. apply H.
Qed.

Lemma dot_zero n : forall d, dot n vzero d = gzero.
Proof.
  induction n as [|n IH]; intros d; cbn [dot]; [reflexivity |].
  unfold vzero at 1. rewrite mul_zero_l, add_zero_l. apply IH.
Qed.

Lemma dot_add n : forall g1 g2 d,
  dot n (vadd g1 g2) d = gadd (dot n g1 d) (dot n g2 d).
Proof.
  induction n as [|n IH]; intros g1 g2 d; cbn [dot];
    [symmetry; apply add_zero_l |].
  unfold vadd at 1.
  rewrite mul_add_r, <- (Grades.add_swap (R := sensitivities)).
  cbn [Grades.gadd sensitivities]. f_equal. apply IH.
Qed.

Lemma dot_scale n : forall s g d, dot n (vscale s g) d = gmul s (dot n g d).
Proof.
  induction n as [|n IH]; intros s g d; cbn [dot];
    [symmetry; apply mul_zero_r |].
  unfold vscale at 1. rewrite mul_add_l, mul_assoc. f_equal. apply IH.
Qed.

Lemma dot_mono n : forall g1 g2 d, vle g1 g2 -> gle (dot n g1 d) (dot n g2 d).
Proof.
  induction n as [|n IH]; intros g1 g2 d H; cbn [dot]; [apply le_refl |].
  apply add_mono; [apply mul_mono; [apply H | apply le_refl] |].
  apply IH. intros y. apply H.
Qed.

Lemma dot_unit n : forall x d, (x < n)%nat -> dot n (vunit x) d = d x.
Proof.
  induction n as [|n IH]; intros x d Hx; [inversion Hx |]. cbn [dot].
  destruct x as [|x].
  - unfold vunit at 1; simpl Nat.eqb.
    rewrite mul_one_l, (dot_ext _ _ vzero), dot_zero;
      [apply (Grades.add_zero_r (R := sensitivities)) | intros y; reflexivity].
  - unfold vunit at 1; simpl Nat.eqb.
    rewrite mul_zero_l, add_zero_l, (dot_ext _ _ (vunit x)).
    + exact (IH x (vtail d) ltac:(lia)).
    + intros y. reflexivity.
Qed.

(** The weight of one variable is at most the whole sum. *)
Lemma dot_var n g d x :
  (x < n)%nat -> vle (vunit x) g -> gle (d x) (dot n g d).
Proof.
  intros Hx Hle. rewrite <- (dot_unit n x d Hx). now apply dot_mono.
Qed.

(** A variable used at least once weighs at most the whole sum. *)
Lemma dot_var1 n g d x :
  (x < n)%nat -> gle gone (g x) -> gle (d x) (dot n g d).
Proof.
  intros Hx Hg. apply dot_var; [exact Hx |]. intros y.
  unfold Grades.vunit. destruct (Nat.eqb_spec y x) as [-> | _];
    [exact Hg | apply le_zero].
Qed.

(** * Grade identities *)

Lemma mul_inf s : s <> gzero -> gmul s inf = inf.
Proof.
  destruct s as [a|]; [| reflexivity]. intros Hs. cbn.
  destruct (is_zero a) eqn:E; [| reflexivity].
  apply is_zero_spec in E. subst. contradiction.
Qed.

Lemma add_shuffle a b c e :
  gadd (gadd (gadd a b) c) e = gadd (gadd a c) (gadd b e).
Proof.
  rewrite <- !add_assoc. f_equal.
  rewrite !add_assoc, (add_comm b c). reflexivity.
Qed.
