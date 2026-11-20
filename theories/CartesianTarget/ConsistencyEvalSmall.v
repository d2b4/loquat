(** Steps of the invariant of C5's evaluator below a bound, for C5's
    consistency (part (c3b) of docs/plans/c5-cons.md): from the
    statements of ConsistencyEvalStmt.v at a fuel [n] ([nb_at n]), those
    at [n + 1] of reflection, the projections, [unglue], application,
    path application and [unglue] along a cofibration, which call
    evaluation, reflection and readback at [n] and read the parts of a
    neutral's type off its reading.

    Source: Written here, following C5's EvalStageExt.v, whose cases of
    these functions it takes.

    System: CartesianTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require Import Evaluation ConsistencyBound ConsistencyClauses
  ConsistencyReadings ConsistencyEvalSyntax ConsistencyEvalStmt.

(** The parts of a type below [k] through a stage are. *)
Ltac nb_parts h := unfold ty_nb, tm_nb, cof_nb, gnb in h; simpl in h; injection h; intros.

(** Unfold the statements at [n] into twenty hypotheses. *)
Ltac nb_destruct H :=
  destruct H as (Hev & Hce & Hcs & Hci & Hnr & Hem & Hsr & Hid & Hua & Hap & Hpa & Hif & Hs1
                 & Hre & Hfs & Hsn & Hug & Hrb & Hrt & Hrc).

Theorem nb_reflect_step n : nb_at n -> nb_reflect (S n).
Proof.
  intros H; nb_destruct H; intros A rho delta e k hA hr he; simpl.
  destruct A as [| A B | A B | A a0 a1 | a T f B | | l | c | | | | A B | A a0 a1];
    try exact he; try reflexivity; try (simpl; split; [exact hA | split; [exact hr | exact he]]).
  - destruct (decide _ _); [| simpl; split; [exact hA | split; [exact hr | exact he]]].
    nb_parts hA; apply Hre; [assumption | exact hr | exact he].
  - nb_parts hA.
    pose proof (vnb_at k _ (Hev c rho delta k hr ltac:(assumption))) as hc.
    destruct (eval n c rho delta dvar) as [| | | | | | | A' rho' delta' | | | |];
      try exact he; try exact I; try reflexivity.
    destruct hc as (h1 & h2); exact (Hre A' rho' delta' e k h1 h2 he).
Qed.

Theorem nb_fst_step n : nb_at n -> nb_fst (S n).
Proof.
  intros H; nb_destruct H; intros a k h; simpl.
  destruct a as [| A rho delta e | | a1 a2 | | | | | | | |]; try exact I; try reflexivity;
    try exact (proj1 h).
  destruct A; try exact I; try reflexivity.
  destruct h as (hA & hr & he); nb_parts hA.
  apply Hre; [assumption | exact hr |]; unfold tm_nb, gnb in *; simpl; rewrite he; reflexivity.
Qed.

Theorem nb_snd_step n : nb_at n -> nb_snd (S n).
Proof.
  intros H; nb_destruct H; intros a x k h hx; simpl.
  destruct a as [| A rho delta e | | a1 a2 | | | | | | | |]; try exact I; try reflexivity;
    try exact (proj2 h).
  destruct A; try exact I; try reflexivity.
  destruct h as (hA & hr & he); nb_parts hA.
  apply Hre; [assumption | apply enb_econs; assumption |].
  unfold tm_nb, gnb in *; simpl; rewrite he; reflexivity.
Qed.

Theorem nb_unglue_step n : nb_at n -> nb_unglue (S n).
Proof.
  intros H; nb_destruct H; intros a k h; simpl.
  destruct a as [| A rho delta e | | | | a1 | | | | | |]; try exact I; try reflexivity; try exact h.
  destruct A; try exact I; try reflexivity.
  destruct h as (hA & hr & he); nb_parts hA.
  apply Hre; [assumption | exact hr |].
  assert (hc : cof_nb k (ccanon (csubst delta c))) by (apply cof_nb_ccanon; assumption).
  unfold tm_nb, cof_nb, gnb in *; simpl; rewrite hc, he; reflexivity.
Qed.

Theorem nb_app_step n : nb_at n -> nb_app (S n).
Proof.
  intros H; nb_destruct H; intros f a k h ha; simpl.
  destruct f as [| A rho delta e | t rho delta | | | | | | | | |]; try exact I; try reflexivity.
  - destruct A; try exact I; try reflexivity.
    destruct h as (hA & hr & he); nb_parts hA.
    destruct (readback n A1 rho delta a) as [u |] eqn:Eu; [| exact I].
    pose proof (Hrb A1 rho delta a k u ltac:(assumption) hr ha Eu) as hu.
    apply Hre; [assumption | apply enb_econs; assumption |].
    unfold tm_nb, gnb in *; simpl; rewrite he, hu; reflexivity.
  - destruct h as (ht & hr); apply vnb_at, Hev; [apply enb_econs; assumption | exact ht].
Qed.

Theorem nb_papp_step n : nb_at n -> nb_papp (S n).
Proof.
  intros H; nb_destruct H; intros p r k h hrd; simpl.
  destruct p as [| A rho delta e | | | f | | | | | | |]; try exact I; try reflexivity.
  - destruct A; try exact I; try reflexivity.
    destruct h as (hA & hr & he); unfold ty_nb, gnb in hA; simpl in hA; injection hA as h1 h2 h3.
    destruct r as [| | j].
    + apply vnb_at, Hev; assumption.
    + apply vnb_at, Hev; assumption.
    + apply Hre; [apply ty_nb_inst; [apply ty_nb_under_inv; exact h1 | exact hrd] | exact hr |].
      unfold tm_nb, dim_nb, gnb in *; simpl; rewrite he; f_equal; exact hrd.
  - exact (h k r (le_n k) hrd).
Qed.

Theorem nb_unglue_at_step n : nb_at n -> nb_unglue_at (S n).
Proof.
  intros H; nb_destruct H; intros a rho delta wf g k ha hr hwf hg k' s hs; simpl.
  destruct (decide _ _).
  - apply Hap; [apply Hfs, hwf, hs | exact (vnb_shift k k' g s hg hs)].
  - apply Hug, hg, hs.
Qed.
