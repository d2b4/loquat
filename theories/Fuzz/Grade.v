(** Sensitivities for Fuzz: the nonnegative rationals extended with
    infinity, with addition, multiplication and their order.

    Source: Written here, following the sensitivities of Reed and Pierce
    (Distance Makes the Types Grow Stronger, ICFP 2010, author's copy):
    a context's annotations range over [ℝ>0 ∪ {∞}] (§2.2, p. 4, and
    p. 5) and a distance vector's over [ℝ≥0 ∪ {∞}] (§6.2, p. 11). Here
    both are [ℚ≥0 ∪ {∞}], zero standing for a variable the paper's
    context leaves out, with rationals in place of reals: the canonical
    rationals [Qc] of the standard library have Leibniz equality and
    need no axioms. Zero times infinity is zero, as the paper sets it
    (p. 4), so the laws of a commutative semiring hold.

    System: Fuzz. Layer: specification.

    License: MIT. *)

From Stdlib Require Import QArith Qcanon Eqdep_dec Bool Arith.

(** * Nonnegative rationals *)

Definition nonneg_b (q : Qc) : bool :=
  if Qclt_le_dec q 0 then false else true.

Lemma nonneg_b_spec q : nonneg_b q = true <-> 0 <= q.
Proof.
  unfold nonneg_b. destruct (Qclt_le_dec q 0) as [H | H]; split; intros E;
    try reflexivity; try discriminate; auto.
  exfalso. exact (Qcle_not_lt _ _ E H).
Qed.

Record nnq : Type := mk_nnq { nval : Qc; nval_nonneg : nonneg_b nval = true }.

Lemma nnq_eq a b : nval a = nval b -> a = b.
Proof.
  destruct a as [a Ha], b as [b Hb]; simpl. intros ->. f_equal.
  apply UIP_dec, bool_dec.
Qed.

Lemma nnq_ge0 a : 0 <= nval a.
Proof. apply nonneg_b_spec, nval_nonneg. Qed.

Lemma nonneg_plus a b : nonneg_b (nval a + nval b) = true.
Proof.
  apply nonneg_b_spec. rewrite <- (Qcplus_0_l 0) at 1.
  apply Qcplus_le_compat; apply nnq_ge0.
Qed.

Lemma nonneg_mult a b : nonneg_b (nval a * nval b) = true.
Proof.
  apply nonneg_b_spec. rewrite <- (Qcmult_0_l (nval b)).
  apply Qcmult_le_compat_r; apply nnq_ge0.
Qed.

Definition q0 : nnq := mk_nnq 0 eq_refl.
Definition q1 : nnq := mk_nnq 1 eq_refl.
Definition qadd a b : nnq := mk_nnq _ (nonneg_plus a b).
Definition qmul a b : nnq := mk_nnq _ (nonneg_mult a b).

Lemma qadd_zero a b : qadd a b = q0 -> a = q0 /\ b = q0.
Proof.
  intros H. apply (f_equal nval) in H. simpl in H.
  pose proof (nnq_ge0 a) as Ha. pose proof (nnq_ge0 b) as Hb.
  split; apply nnq_eq; simpl; apply Qcle_antisym; auto.
  - rewrite <- H, <- (Qcplus_0_r (nval a)) at 1.
    apply Qcplus_le_compat; [apply Qcle_refl | exact Hb].
  - rewrite <- H, <- (Qcplus_0_l (nval b)) at 1.
    apply Qcplus_le_compat; [exact Ha | apply Qcle_refl].
Qed.

Lemma qmul_zero a b : qmul a b = q0 -> a = q0 \/ b = q0.
Proof.
  intros H. apply (f_equal nval) in H. simpl in H.
  destruct (Qcmult_integral _ _ H); [left | right]; now apply nnq_eq.
Qed.

(** * Sensitivities *)

Inductive grade : Type := fin (a : nnq) | inf.

Definition is_zero (a : nnq) : bool :=
  if Qc_eq_dec (nval a) 0 then true else false.

Lemma is_zero_spec a : is_zero a = true <-> a = q0.
Proof.
  unfold is_zero. destruct (Qc_eq_dec (nval a) 0) as [H | H]; split; intros E;
    try reflexivity; try discriminate.
  - now apply nnq_eq.
  - subst. now elim H.
Qed.

Definition gzero : grade := fin q0.
Definition gone : grade := fin q1.
Definition two : grade := fin (qadd q1 q1).

Definition gadd (r s : grade) : grade :=
  match r, s with
  | fin a, fin b => fin (qadd a b)
  | _, _ => inf
  end.

Definition gmul (r s : grade) : grade :=
  match r, s with
  | fin a, fin b => fin (qmul a b)
  | fin a, inf | inf, fin a => if is_zero a then gzero else inf
  | inf, inf => inf
  end.

(** [r <= s]: sensitivity [r] is at most [s]. *)
Definition gle (r s : grade) : Prop :=
  match r, s with
  | fin a, fin b => nval a <= nval b
  | _, inf => True
  | inf, fin _ => False
  end.

(** * Laws *)

Ltac nnq_ring := apply nnq_eq; simpl; ring.

Ltac zero_cases :=
  repeat match goal with
  | |- context [is_zero ?a] =>
      let E := fresh "E" in destruct (is_zero a) eqn:E
  end;
  repeat match goal with
  | E : is_zero _ = true |- _ => apply is_zero_spec in E; subst
  | E : is_zero _ = false |- _ =>
      apply not_true_iff_false in E; rewrite is_zero_spec in E
  end.

Lemma add_assoc r s u : gadd r (gadd s u) = gadd (gadd r s) u.
Proof. destruct r, s, u; simpl; f_equal; try nnq_ring; reflexivity. Qed.

Lemma add_comm r s : gadd r s = gadd s r.
Proof. destruct r, s; simpl; f_equal; try nnq_ring; reflexivity. Qed.

Lemma add_zero_l r : gadd gzero r = r.
Proof. unfold gzero. destruct r; simpl; f_equal; try nnq_ring; reflexivity. Qed.

Lemma qmul_q0_l a : qmul q0 a = q0.
Proof. nnq_ring. Qed.

Lemma qmul_q0_r a : qmul a q0 = q0.
Proof. nnq_ring. Qed.

Lemma mul_comm r s : gmul r s = gmul s r.
Proof. destruct r, s; simpl; f_equal; try nnq_ring; reflexivity. Qed.

Lemma mul_zero_l r : gmul gzero r = gzero.
Proof.
  unfold gzero. destruct r; simpl; [f_equal; nnq_ring | reflexivity].
Qed.

Lemma mul_zero_r r : gmul r gzero = gzero.
Proof. rewrite mul_comm. apply mul_zero_l. Qed.

Lemma mul_one_l r : gmul gone r = r.
Proof.
  unfold gone. destruct r; simpl; [f_equal; nnq_ring | reflexivity].
Qed.

Lemma mul_one_r r : gmul r gone = r.
Proof. rewrite mul_comm. apply mul_one_l. Qed.

Lemma mul_assoc r s u : gmul r (gmul s u) = gmul (gmul r s) u.
Proof.
  unfold gzero.
  destruct r as [a|], s as [b|], u as [c|]; simpl; zero_cases; simpl;
    rewrite ?qmul_q0_l, ?qmul_q0_r in *; zero_cases; simpl;
    rewrite ?qmul_q0_l, ?qmul_q0_r in *;
    try reflexivity; try (f_equal; nnq_ring);
    repeat match goal with
    | H : qmul _ _ = q0 |- _ => apply qmul_zero in H as [H | H]; subst
    end; try contradiction; congruence.
Qed.

Lemma is_zero_qadd a b : is_zero (qadd a b) = is_zero a && is_zero b.
Proof.
  destruct (is_zero a) eqn:Ea, (is_zero b) eqn:Eb; simpl;
    rewrite ?is_zero_spec in Ea, Eb; subst.
  - apply is_zero_spec. nnq_ring.
  - apply not_true_iff_false. rewrite is_zero_spec. intros H.
    apply qadd_zero in H as [_ H]. rewrite H in Eb. discriminate.
  - apply not_true_iff_false. rewrite is_zero_spec. intros H.
    apply qadd_zero in H as [H _]. rewrite H in Ea. discriminate.
  - apply not_true_iff_false. rewrite is_zero_spec. intros H.
    apply qadd_zero in H as [H _]. rewrite H in Ea. discriminate.
Qed.

Lemma mul_add_r r s u : gmul (gadd r s) u = gadd (gmul r u) (gmul s u).
Proof.
  unfold gzero. destruct r as [a|], s as [b|], u as [c|]; simpl;
    rewrite ?is_zero_qadd; zero_cases; simpl; unfold gzero;
    try reflexivity; f_equal; nnq_ring.
Qed.

Lemma mul_add_l r s u : gmul u (gadd r s) = gadd (gmul u r) (gmul u s).
Proof. rewrite !(mul_comm u). apply mul_add_r. Qed.

Lemma le_refl r : gle r r.
Proof. destruct r; simpl; [apply Qcle_refl | exact I]. Qed.

Lemma le_trans r s u : gle r s -> gle s u -> gle r u.
Proof.
  destruct r, s, u; simpl; try tauto. apply Qcle_trans.
Qed.

Lemma le_zero r : gle gzero r.
Proof. unfold gzero. destruct r; simpl; [apply nnq_ge0 | exact I]. Qed.

Lemma add_mono r s u v : gle r s -> gle u v -> gle (gadd r u) (gadd s v).
Proof.
  destruct r, s, u, v; simpl; try tauto. apply Qcplus_le_compat.
Qed.

Lemma qmul_mono a b c d :
  nval a <= nval b -> nval c <= nval d -> nval a * nval c <= nval b * nval d.
Proof.
  intros H1 H2. apply Qcle_trans with (nval b * nval c).
  - apply Qcmult_le_compat_r; [exact H1 | apply nnq_ge0].
  - rewrite !(Qcmult_comm (nval b)).
    apply Qcmult_le_compat_r; [exact H2 | apply nnq_ge0].
Qed.

Lemma le_q0 a : nval a <= nval q0 -> a = q0.
Proof.
  intros H. apply nnq_eq. apply Qcle_antisym; [exact H | apply nnq_ge0].
Qed.

Lemma mul_mono r s u v : gle r s -> gle u v -> gle (gmul r u) (gmul s v).
Proof.
  unfold gzero. destruct r as [a|], s as [b|], u as [c|], v as [d|]; simpl;
    intros H1 H2; try contradiction; zero_cases;
    repeat match goal with H : nval ?x <= nval q0 |- _ =>
      apply le_q0 in H; subst end;
    simpl; rewrite ?Qcmult_0_l, ?Qcmult_0_r;
    try exact I; try contradiction; try apply Qcle_refl; try apply nnq_ge0;
    apply qmul_mono; assumption.
Qed.

Example inf_absorbs : gadd gone inf = inf /\ gmul gzero inf = gzero.
Proof. split; [reflexivity | apply mul_zero_l]. Qed.
