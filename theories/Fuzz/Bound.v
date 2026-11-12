(** Metric preservation for Fuzz: a well-typed term, closed by two
    substitutions whose values lie at given distances, evaluates to two
    values at most the sensitivity-weighted sum of those distances
    apart. In particular a term [s]-sensitive in a number moves at most
    [s] times as far as its input.

    Source: Written here, following the metric preservation theorem of
    Reed and Pierce (Distance Makes the Types Grow Stronger, ICFP 2010,
    author's copy), Theorem 6.4 (p. 11), in the form of their
    fundamental lemma, Lemma A.2 (p. 13): the conclusion is the logical
    relation of `Fuzz/Relation.v` (their Fig. 7 with no step index),
    not their metric of Fig. 5, and is proved by induction on the
    typing derivation and inversion of the sensitivity judgment.

    System: Fuzz. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import QArith List Relations Arith Lia.
From Loquat.LibSteps Require Import Steps.
From Loquat.LibGrades Require Grades.
From Loquat.Fuzz Require Import Grade Syntax Sigma Typing Sensitivity
  Substitution Determinism Metric Relation.
Import ListNotations.

Implicit Types (t u v w : tm) (sigma : nat -> tm) (g d : vec).

Ltac cong F :=
  apply (steps_cong F); [intros ? ? ?; eauto using step, value |].

(** * Metric preservation *)

Theorem metric_preservation G t A : has_type G t A ->
  forall g d sigma1 sigma2, sens g t -> Vsubst G d sigma1 sigma2 ->
  E A (dot (length G) g d) (subst sigma1 t) (subst sigma2 t).
Proof.
  induction 1 as [G x A Hx | G A B t Ht IH | G A B t u Ht IHt Hu IHu
                 | G A B t u Ht IHt Hu IHu | G A B C t u Ht IHt Hu IHu
                 | G s A t Ht IH | G s A C t u Ht IHt Hu IHu | G q
                 | G t u Ht IHt Hu IHu];
    intros g d sigma1 sigma2 Hg Hsig; simpl.
  - (* var *)
    apply sens_var_inv in Hg. pose proof (proj1 Hsig x A Hx) as HV.
    exists (sigma1 x), (sigma2 x).
    split; [constructor | split; [constructor |]].
    eapply V_mono; [exact HV |]. apply dot_var; [| exact Hg].
    apply nth_error_Some. congruence.
  - (* lam *)
    apply sens_lam_inv in Hg as (g' & Hle & Hg').
    destruct (Vsubst_typed _ _ _ _ _ _ (T_lam G A B t Ht) Hsig) as [Ht1 Ht2].
    exists (lam A (subst (up sigma1) t)), (lam A (subst (up sigma2) t)).
    split; [constructor | split; [constructor |]].
    split; [exact Ht1 | split; [exact Ht2 |]].
    exists (subst (up sigma1) t), (subst (up sigma2) t).
    split; [reflexivity | split; [reflexivity |]]. intros r' w1 w2 Hw.
    rewrite (subst1_up w1 sigma1) by apply (proj1 (proj2 Hsig)).
    rewrite (subst1_up w2 sigma2) by apply (proj2 (proj2 Hsig)).
    destruct (IH (vcons gone g') (vcons r' d) _ _ Hg'
                 (Vsubst_cons _ _ _ _ _ _ _ _ Hsig Hw))
      as (u1 & u2 & Hu1 & Hu2 & HV).
    exists u1, u2. split; [exact Hu1 | split; [exact Hu2 |]].
    eapply V_mono; [exact HV |].
    change (length (A :: G)) with (S (length G)). rewrite dot_cons.
    rewrite mul_one_l, (add_comm r').
    apply add_mono; [apply dot_mono, Hle | apply le_refl].
  - (* app *)
    apply sens_app_inv in Hg as (g1 & g2 & Hle & Hg1 & Hg2).
    destruct (IHt g1 d _ _ Hg1 Hsig)
      as (f1 & f2 & Hf1 & Hf2 & (_ & _ & t1 & t2 & -> & -> & Hf)).
    destruct (IHu g2 d _ _ Hg2 Hsig) as (w1 & w2 & Hw1 & Hw2 & HVw).
    destruct (V_value _ _ _ _ HVw) as [Hv1 Hv2].
    destruct (Hf _ _ _ HVw) as (u1 & u2 & Hu1 & Hu2 & HV).
    exists u1, u2. split; [| split].
    + eapply steps_trans; [cong (fun x => app x (subst sigma1 u)); exact Hf1 |].
      eapply steps_trans; [cong (app (lam A t1)); exact Hw1 |].
      apply (steps_step _ _ _ (S_beta _ _ _ Hv1)). exact Hu1.
    + eapply steps_trans; [cong (fun x => app x (subst sigma2 u)); exact Hf2 |].
      eapply steps_trans; [cong (app (lam A t2)); exact Hw2 |].
      apply (steps_step _ _ _ (S_beta _ _ _ Hv2)). exact Hu2.
    + eapply V_mono; [exact HV |]. rewrite <- dot_add. apply dot_mono, Hle.
  - (* pair *)
    apply sens_pair_inv in Hg as (g1 & g2 & Hle & Hg1 & Hg2).
    destruct (IHt g1 d _ _ Hg1 Hsig) as (p1 & p2 & Hp1 & Hp2 & HVp).
    destruct (IHu g2 d _ _ Hg2 Hsig) as (q1 & q2 & Hq1 & Hq2 & HVq).
    destruct (V_typed _ _ _ _ HVp) as [Hpt1 Hpt2].
    destruct (V_typed _ _ _ _ HVq) as [Hqt1 Hqt2].
    destruct (V_value _ _ _ _ HVp) as [Hpv1 Hpv2].
    exists (pair p1 q1), (pair p2 q2). split; [| split].
    + eapply steps_trans;
        [cong (fun x => pair x (subst sigma1 u)); exact Hp1 |].
      cong (pair p1); exact Hq1.
    + eapply steps_trans;
        [cong (fun x => pair x (subst sigma2 u)); exact Hp2 |].
      cong (pair p2); exact Hq2.
    + split; [constructor; assumption | split; [constructor; assumption |]].
      exists p1, q1, p2, q2, (dot (length G) g1 d), (dot (length G) g2 d).
      split; [reflexivity | split; [reflexivity |]].
      split; [| split; assumption].
      rewrite <- dot_add. apply dot_mono, Hle.
  - (* letpair *)
    apply sens_letpair_inv in Hg as (g1 & g2 & Hle & Hg1 & Hg2).
    destruct (IHt g1 d _ _ Hg1 Hsig) as (s1 & s2 & Hs1 & Hs2 &
      (_ & _ & p1 & q1 & p2 & q2 & r1 & r2 & -> & -> & Hr & HV1 & HV2)).
    destruct (V_value _ _ _ _ HV1) as [Hp1 Hp2].
    destruct (V_value _ _ _ _ HV2) as [Hq1 Hq2].
    destruct (IHu _ _ _ _ Hg2 (Vsubst_cons _ _ _ _ _ _ _ _
                 (Vsubst_cons _ _ _ _ _ _ _ _ Hsig HV1) HV2))
      as (u1 & u2 & Hu1 & Hu2 & HV).
    exists u1, u2. split; [| split].
    + eapply steps_trans;
        [cong (fun x => letpair x (subst (up (up sigma1)) u)); exact Hs1 |].
      apply (steps_step _ _ _ (S_letpair_pair _ _ _ Hp1 Hq1)).
      rewrite subst2_up by apply (proj1 (proj2 Hsig)). exact Hu1.
    + eapply steps_trans;
        [cong (fun x => letpair x (subst (up (up sigma2)) u)); exact Hs2 |].
      apply (steps_step _ _ _ (S_letpair_pair _ _ _ Hp2 Hq2)).
      rewrite subst2_up by apply (proj2 (proj2 Hsig)). exact Hu2.
    + eapply V_mono; [exact HV |].
      change (length (B :: A :: G)) with (S (S (length G))).
      rewrite !dot_cons, !mul_one_l.
      eapply le_trans; [| apply dot_mono, Hle]. rewrite dot_add.
      rewrite add_assoc, (add_comm r2 r1).
      apply add_mono; [exact Hr | apply le_refl].
  - (* box *)
    apply sens_box_inv in Hg as (g' & Hle & Hg').
    destruct (IH g' d _ _ Hg' Hsig) as (w1 & w2 & Hw1 & Hw2 & HV).
    destruct (V_typed _ _ _ _ HV) as [Hwt1 Hwt2].
    exists (box s w1), (box s w2).
    split; [cong (box s); exact Hw1 | split; [cong (box s); exact Hw2 |]].
    split; [constructor; assumption | split; [constructor; assumption |]].
    exists w1, w2, (dot (length G) g' d).
    split; [reflexivity | split; [reflexivity | split; [| exact HV]]].
    rewrite <- dot_scale. apply dot_mono, Hle.
  - (* letbox *)
    apply sens_letbox_inv in Hg as (g1 & g2 & Hle & Hg1 & Hg2).
    destruct (IHt g1 d _ _ Hg1 Hsig) as (b1 & b2 & Hb1 & Hb2 &
      (_ & _ & w1 & w2 & r' & -> & -> & Hr & HV)).
    destruct (V_value _ _ _ _ HV) as [Hv1 Hv2].
    destruct (IHu _ _ _ _ Hg2 (Vsubst_cons _ _ _ _ _ _ _ _ Hsig HV))
      as (u1 & u2 & Hu1 & Hu2 & HVu).
    exists u1, u2. split; [| split].
    + eapply steps_trans;
        [cong (fun x => letbox s x (subst (up sigma1) u)); exact Hb1 |].
      apply (steps_step _ _ _ (S_letbox_box _ _ _ _ Hv1)).
      rewrite subst1_up by apply (proj1 (proj2 Hsig)). exact Hu1.
    + eapply steps_trans;
        [cong (fun x => letbox s x (subst (up sigma2) u)); exact Hb2 |].
      apply (steps_step _ _ _ (S_letbox_box _ _ _ _ Hv2)).
      rewrite subst1_up by apply (proj2 (proj2 Hsig)). exact Hu2.
    + eapply V_mono; [exact HVu |].
      change (length (A :: G)) with (S (length G)). rewrite dot_cons.
      eapply le_trans; [| apply dot_mono, Hle]. rewrite dot_add.
      apply add_mono; [exact Hr | apply le_refl].
  - (* const *)
    exists (const q), (const q). split; [constructor | split; [constructor |]].
    split; [constructor | split; [constructor |]]. exists q, q.
    split; [reflexivity | split; [reflexivity | apply qdist_le_refl]].
  - (* add *)
    apply sens_add_inv in Hg as (g1 & g2 & Hle & Hg1 & Hg2).
    destruct (IHt g1 d _ _ Hg1 Hsig)
      as (c1 & c2 & Hc1 & Hc2 & (_ & _ & a1 & a2 & -> & -> & Ha)).
    destruct (IHu g2 d _ _ Hg2 Hsig)
      as (e1 & e2 & He1 & He2 & (_ & _ & b1 & b2 & -> & -> & Hb)).
    exists (const (a1 + b1)), (const (a2 + b2)). split; [| split].
    + eapply steps_trans; [cong (fun x => add x (subst sigma1 u)); exact Hc1 |].
      eapply steps_trans; [cong (add (const a1)); exact He1 |].
      apply (steps_step _ _ _ (S_add_const a1 b1)). constructor.
    + eapply steps_trans; [cong (fun x => add x (subst sigma2 u)); exact Hc2 |].
      eapply steps_trans; [cong (add (const a2)); exact He2 |].
      apply (steps_step _ _ _ (S_add_const a2 b2)). constructor.
    + split; [constructor | split; [constructor |]].
      exists (a1 + b1), (a2 + b2).
      split; [reflexivity | split; [reflexivity |]].
      eapply qdist_le_mono; [apply qdist_le_add; [exact Ha | exact Hb] |].
      rewrite <- dot_add. apply dot_mono, Hle.
Qed.

(** * Sensitivity in one number *)

(** A term of type [TNum] that is [s]-sensitive in its one variable of
    type [TNum] takes inputs at most [r] apart to results at most
    [s * r] apart. *)
Corollary sensitivity_num t s a b r :
  has_type [TNum] t TNum -> sens (vcons s vzero) t -> qdist_le (a - b) r ->
  exists c1 c2, steps (subst1 (const a) t) (const c1) /\
    steps (subst1 (const b) t) (const c2) /\ qdist_le (c1 - c2) (gmul s r).
Proof.
  intros Ht Hs Hab.
  pose (sig := fun a => scons (const a) (fun _ => const 0)).
  assert (Hsig : Vsubst [TNum] (vcons r vzero) (sig a) (sig b)).
  { split; [| split].
    - intros [|x] A Hx; simpl in Hx;
        [injection Hx as <- | destruct x; discriminate].
      split; [constructor | split; [constructor |]]. exists a, b.
      split; [reflexivity | split; [reflexivity | exact Hab]].
    - intros [|x] tau; reflexivity.
    - intros [|x] tau; reflexivity. }
  destruct (metric_preservation _ _ _ Ht _ _ _ _ Hs Hsig)
    as (u1 & u2 & Hu1 & Hu2 & (_ & _ & c1 & c2 & -> & -> & Hc)).
  exists c1, c2. unfold subst1.
  rewrite (typed_subst_agree _ _ _ Ht (scons (const a) var) (sig a)),
    (typed_subst_agree _ _ _ Ht (scons (const b) var) (sig b))
    by (intros [|x] Hx; [reflexivity | simpl in Hx; lia]).
  split; [exact Hu1 | split; [exact Hu2 |]].
  eapply qdist_le_mono; [exact Hc |].
  change (length [TNum]) with (S O). rewrite dot_cons. cbn [dot].
  rewrite (Grades.add_zero_r (R := sensitivities)). apply le_refl.
Qed.
