(** Lower bounds on sensitivities, for NumFuzz's checker. The least
    sensitivity of a term need not be attained: the rules for [letin]
    and [case] scale by any [s > 0], so the sensitivities a term may
    take can form an open interval. A bound is attained ([ge a]) or
    strict ([gt a]). Sums and maxima are computed on bounds exactly: a
    grade meets the combined bound exactly when grades meeting the
    parts combine below it. Products and scales are in
    NumFuzz.ScaledBounds.

    Source: Written here, for the strict lower bounds of the owner
    decision of 2026-10-21 (docs/process/backlog.md), which extend the
    least sensitivities of the bottom-up inference of Kellison and Hsu
    (Numerical Fuzz: A Type System for Rounding Error Analysis, arXiv
    2405.04612v2, §6.1, Fig. 10, p. 26), whose rules for [letin] and
    [case] take [s > 0] in the declarative system.

    System: NumFuzz. Layer: algorithms.
    Dependencies: Fuzz.Grade, Fuzz.SensInference, Stdlib.

    License: MIT. *)

From Stdlib Require Import QArith Qcanon Lqa Bool Arith Lia.
From Loquat.Fuzz Require Import Grade.
From Loquat.Fuzz Require SensInference.

(** * Rationals *)

(** Arithmetic on the nonnegative rationals is checked in [Q], where
    [lra] and [nra] work. *)
Lemma this_plus (x y : Qc) : (this (x + y) == this x + this y)%Q.
Proof. apply Qred_correct. Qed.

Lemma this_mult (x y : Qc) : (this (x * y) == this x * this y)%Q.
Proof. apply Qred_correct. Qed.

Lemma this_inv (x : Qc) : (this (/ x) == / this x)%Q.
Proof. apply Qred_correct. Qed.

Lemma this_zero : (this 0 == 0)%Q.
Proof. reflexivity. Qed.

Lemma this_one : (this 1 == 1)%Q.
Proof. reflexivity. Qed.

Lemma nnq_ge0q (a : nnq) : (0 <= this (nval a))%Q.
Proof. exact (nnq_ge0 a). Qed.

Lemma nnq_pos (a : nnq) : a <> q0 -> (0 < this (nval a))%Q.
Proof.
  intros H. destruct (Qlt_le_dec 0 (this (nval a))) as [Hl | Hl]; [exact Hl|].
  exfalso. apply H, nnq_eq, Qc_is_canon. cbn. apply Qle_antisym;
    [exact Hl | apply nnq_ge0q].
Qed.

(** Every nonnegative rational names a sensitivity. *)
Lemma nnq_of (q : Q) : (0 <= q)%Q -> {a : nnq | (this (nval a) == q)%Q}.
Proof.
  intros H. assert (E : nonneg_b (Q2Qc q) = true).
  { apply nonneg_b_spec. unfold Qcle. cbn. now rewrite Qred_correct. }
  exists (mk_nnq _ E). cbn. apply Qred_correct.
Defined. (* computes: a sensitivity, used in definitions *)

Ltac nonneg :=
  repeat match goal with
  | a : nnq |- _ =>
      lazymatch goal with
      | _ : (0 <= this (nval a))%Q |- _ => fail
      | _ => pose proof (nnq_ge0q a)
      end
  end.

(** Unfold the order of [Qc] into [Q]'s. *)
Ltac to_q :=
  unfold Qcle, Qclt in *; cbn [nval qadd qmul q0 q1] in *;
  rewrite ?this_plus, ?this_mult, ?this_inv, ?this_zero, ?this_one in *;
  nonneg.

(** [b / s], for [s] nonzero. *)
Lemma nonneg_div (b s : nnq) : nonneg_b (nval b * / nval s) = true.
Proof.
  apply nonneg_b_spec. unfold Qcle. rewrite this_mult, this_inv, this_zero.
  apply Qmult_le_0_compat; [apply nnq_ge0q | apply Qinv_le_0_compat, nnq_ge0q].
Qed.

Definition qdiv (b s : nnq) : nnq := mk_nnq _ (nonneg_div b s).

(** * The strict order, and totality *)

Definition glt (r s : grade) : Prop :=
  match r, s with
  | fin a, fin b => nval a < nval b
  | fin _, inf => True
  | inf, _ => False
  end.

Lemma gle_total r s : gle r s \/ gle s r.
Proof.
  destruct r as [a|], s as [b|]; cbn; auto. to_q.
  destruct (Qlt_le_dec (this (nval a)) (this (nval b))); [left|right]; lra.
Qed.

(** * Bounds *)

(** A lower bound on a sensitivity: attained, or strict, at a finite
    sensitivity. *)
Inductive bnd : Type :=
| ge (a : grade)
| gt (a : nnq).

Definition sat (r : grade) (b : bnd) : Prop :=
  match b with
  | ge a => gle a r
  | gt a => glt (fin a) r
  end.

Definition sat_dec r b : {sat r b} + {~ sat r b}.
Proof.
  destruct b as [a|a]; cbn.
  - apply SensInference.gle_dec.
  - destruct r as [c|]; cbn; [|now left].
    destruct (Qclt_le_dec (nval a) (nval c)) as [H|H]; [now left|right].
    intros H'. exact (Qcle_not_lt _ _ H H').
Defined. (* computes: a decider, run by reduction *)

(** Infinity meets every bound, so every bound is met. *)
Lemma sat_inf b : sat inf b.
Proof. destruct b as [[]|]; exact I. Qed.

Lemma sat_mono r r' b : sat r b -> gle r r' -> sat r' b.
Proof.
  destruct b as [a|a]; cbn; [apply le_trans|].
  destruct r as [c|], r' as [d|]; cbn; try tauto. to_q. lra.
Qed.

(** * Sums *)

Definition badd (b c : bnd) : bnd :=
  match b, c with
  | ge a, ge a' => ge (gadd a a')
  | ge inf, gt _ | gt _, ge inf => ge inf
  | ge (fin a), gt a' | gt a, ge (fin a') | gt a, gt a' => gt (qadd a a')
  end.

Lemma sat_badd r b c :
  sat r (badd b c) <->
  exists r1 r2, sat r1 b /\ sat r2 c /\ gle (gadd r1 r2) r.
Proof.
  split.
  - destruct r as [p|]; [|intros _; exists inf, inf; repeat split;
      apply sat_inf].
    destruct b as [[a|]|a], c as [[a'|]|a']; cbn; intros H; try contradiction.
    + exists (fin a), (fin a'). cbn. to_q. repeat split; lra.
    + to_q. destruct (nnq_of (this (nval p) - this (nval a))) as [d Hd];
        [lra|]. exists (fin a), (fin d). cbn. to_q. repeat split; lra.
    + to_q. destruct (nnq_of (this (nval p) - this (nval a'))) as [d Hd];
        [lra|]. exists (fin d), (fin a'). cbn. to_q. repeat split; lra.
    + to_q.
      set (e := ((this (nval p) - this (nval a) - this (nval a')) / 2)%Q).
      assert (He : (e * 2 == this (nval p) - this (nval a)
        - this (nval a'))%Q) by (unfold e; field).
      destruct (nnq_of (this (nval a) + e)%Q) as [d Hd]; [nra|].
      destruct (nnq_of (this (nval a') + e)%Q) as [d' Hd']; [nra|].
      exists (fin d), (fin d'). cbn. to_q. repeat split; lra.
  - intros (r1 & r2 & H1 & H2 & H). apply sat_mono with (gadd r1 r2);
      [|exact H]. clear H r.
    destruct b as [a|a], c as [a'|a']; cbn in *;
      repeat match goal with
      | r : grade |- _ => destruct r
      end; cbn in *; try tauto; to_q; lra.
Qed.

(** * Maxima *)

Definition bmax (b c : bnd) : bnd :=
  match b, c with
  | ge a, ge a' => ge (if SensInference.gle_dec a a' then a' else a)
  | gt a, gt a' =>
      gt (if SensInference.gle_dec (fin a) (fin a') then a' else a)
  | ge a, gt a' | gt a', ge a =>
      if SensInference.gle_dec a (fin a') then gt a' else ge a
  end.

Lemma sat_bmax r b c : sat r (bmax b c) <-> sat r b /\ sat r c.
Proof.
  destruct b as [a|a], c as [a'|a']; unfold bmax;
    repeat match goal with
    | |- context [SensInference.gle_dec ?x ?y] =>
        destruct (SensInference.gle_dec x y)
    end; cbn in *;
    repeat match goal with
    | r : grade |- _ => destruct r
    end; cbn in *; try tauto; to_q; split; intros; try lra;
    match goal with
    | H : ~ _ |- _ => apply Qnot_le_lt in H
    end; lra.
Qed.
