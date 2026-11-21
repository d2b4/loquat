(** The conversions of D5-Lvl's lifts that hold by the levels'
    arithmetic (part (l5d1) of docs/plans/d5-levels.md): two terms
    using the same constants, whose instances are equal at every
    assignment meeting the constraints, are convertible
    ([pconvtm_inst]); so a lift across no gap is the code itself
    ([pconvtm_lift_refl]), and two lifts in a row are one lift across
    both gaps ([pconvtm_lift_lift]). Lifts of convertible codes across
    equal gaps are convertible ([pconvtm_lift_gap]), and the
    entailment decides when two gaps from one level are equal
    ([lgap_eqb], [pconvtm_lift_gapb]): the half of the comparison of
    lifts by their gaps that a decider's answer "convertible" rests on.
    Example: a lift from [u] to [max(u, v)] and one to [max(v, u)]
    ([lift_max_comm]).

    Source: Written here, following the scratch file of the experiment
    docs/experiments/level-variables.md (batch 6), whose
    [pconv_lift_refl] and [pconv_lift_lift] are [pconvtm_lift_refl] and
    [pconvtm_lift_lift], here with a signature and a local context, as
    LevelCtxJudgments.v states the judgments.

    System: MLTTTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import Lia Bool.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import DeclarativeTyping DeclarativeInstances.
From Loquat.MLTTTarget.Levels Require Import LevelExpr LevelEntail LevelTerms LevelSig
  LevelSigJudgments LevelCtx LevelCtxJudgments LevelCtxCodes.
Import DeclarativeTypingData.

(** * Lifts in D5 *)

Lemma lifts_lifts m n a : lifts m (lifts n a) = lifts (m + n) a.
Proof. induction m as [|m IH]; cbn; [reflexivity | now rewrite IH]. Qed.

Lemma convtm_lifts {Γ j a a'} n : [Γ |- a ≅ a' : U j] -> [Γ |- lifts n a ≅ lifts n a' : U (n + j)].
Proof. intros H; induction n as [|n IH]; cbn; [exact H | exact (TermcLiftCong IH)]. Qed.

(** * Terms with equal instances *)

(** Two terms with equal uses and equal instances at every assignment
    meeting the constraints are convertible at the type of the
    first. *)
Lemma pconvtm_inst Σ C Γ t u A : PTyping Σ C Γ t A ->
  (forall s, csat s C -> uses s u = uses s t /\ forall κ, pinst s κ t = pinst s κ u) ->
  PConvTerm Σ C Γ t u A.
Proof.
  intros Ht Htu s Hs; destruct (Ht s Hs) as (HG & Hut & HuA & V0 & HV0 & HcG & Hct & HcA & K).
  destruct (Htu s Hs) as (Hus & Hi).
  split; [exact HG |]; split; [exact Hut |]; split; [unfold uses_ok; rewrite Hus; exact Hut |].
  split; [exact HuA |]; exists V0; split; [exact HV0 |]; split; [exact HcG |]; split; [exact Hct |].
  split; [unfold covers; rewrite Hus; exact Hct |]; split; [exact HcA |].
  intros V HV Hv; destruct (K V HV Hv) as [J]; constructor.
  unfold iat; rewrite <- Hi; exact (TermRefl J).
Qed.

(** * Lifts by the levels' arithmetic *)

(** A lift across no gap is the code itself. *)
Lemma pconvtm_lift_refl Σ C Γ e1 e2 a : (forall s, csat s C -> leval s e1 = leval s e2) ->
  PTyping Σ C Γ a (pSort e1) -> PConvTerm Σ C Γ (pLift e1 e2 a) a (pSort e2).
Proof.
  intros H Ha; apply pconvtm_inst.
  - apply ptm_lift; [intros s Hs; rewrite (H s Hs); lia | exact Ha].
  - intros s Hs; split; [reflexivity |]; intros κ; cbn [pinst].
    rewrite (H s Hs); replace (leval s e2 - leval s e2) with 0 by lia; reflexivity.
Qed.

(** Two lifts in a row are one lift across both gaps. *)
Lemma pconvtm_lift_lift Σ C Γ e0 e1 e2 a :
  (forall s, csat s C -> leval s e0 <= leval s e1 /\ leval s e1 <= leval s e2) ->
  PTyping Σ C Γ a (pSort e0) ->
  PConvTerm Σ C Γ (pLift e1 e2 (pLift e0 e1 a)) (pLift e0 e2 a) (pSort e2).
Proof.
  intros H Ha; apply pconvtm_inst.
  - apply ptm_lift; [intros s Hs; apply (H s Hs) |].
    apply ptm_lift; [intros s Hs; apply (H s Hs) | exact Ha].
  - intros s Hs; split; [reflexivity |]; intros κ; cbn [pinst].
    rewrite lifts_lifts; f_equal; destruct (H s Hs); lia.
Qed.

(** Lifts of convertible codes across equal gaps, from one level to
    one level, are convertible. *)
Lemma pconvtm_lift_gap Σ C Γ e1 e2 e1' e2' a a' :
  (forall s, csat s C -> leval s e1 = leval s e1' /\ leval s e2 = leval s e2' /\
    leval s e1 <= leval s e2) ->
  PConvTerm Σ C Γ a a' (pSort e1) ->
  PConvTerm Σ C Γ (pLift e1 e2 a) (pLift e1' e2' a') (pSort e2).
Proof.
  intros H D s Hs; destruct (H s Hs) as (E1 & E2 & Hle).
  destruct (D s Hs) as (HG & Ha & Ha' & _ & V0 & HV0 & HcG & Hca & Hca' & _ & K).
  split; [exact HG |]; split; [exact Ha |]; split; [exact Ha' |]; split; [intros ? ? [] |].
  exists V0; split; [exact HV0 |]; split; [exact HcG |]; split; [exact Hca |].
  split; [exact Hca' |]; split; [intros ? ? [] |].
  intros V HV Hv; destruct (K V HV Hv) as [J]; constructor; unfold iat in *; cbn [pinst] in *.
  rewrite <- E1, <- E2.
  pose proof (convtm_lifts (leval s e2 - leval s e1) J) as J'.
  replace (leval s e2 - leval s e1 + leval s e1) with (leval s e2) in J' by lia.
  exact J'.
Qed.

(** The comparison of two gaps, decided by the entailment: the same
    first level, the same second level, and the first at most the
    second. *)
Definition lgap_eqb (C : list cstr) (e1 e2 e1' e2' : lvl) : bool :=
  centails C (CEq e1 e1') && centails C (CEq e2 e2') && centails C (CLe e1 e2).

Lemma lgap_eqb_sound C e1 e2 e1' e2' : lgap_eqb C e1 e2 e1' e2' = true ->
  forall s, csat s C -> leval s e1 = leval s e1' /\ leval s e2 = leval s e2' /\
    leval s e1 <= leval s e2.
Proof.
  unfold lgap_eqb; intros H s Hs; apply andb_true_iff in H as [H H3];
    apply andb_true_iff in H as [H1 H2].
  pose proof (centails_sound _ _ H1 s Hs); pose proof (centails_sound _ _ H2 s Hs);
    pose proof (centails_sound _ _ H3 s Hs); cbn in *; lia.
Qed.

Theorem pconvtm_lift_gapb Σ C Γ e1 e2 e1' e2' a a' : lgap_eqb C e1 e2 e1' e2' = true ->
  PConvTerm Σ C Γ a a' (pSort e1) ->
  PConvTerm Σ C Γ (pLift e1 e2 a) (pLift e1' e2' a') (pSort e2).
Proof. intros H; apply pconvtm_lift_gap, lgap_eqb_sound, H. Qed.

(** * Example: a lift from [u] to [max(u, v)] and one to [max(v, u)] *)

Example lift_max_comm : PConvTerm nil nil nil
  (pLift (LVar 0) (LMax (LVar 0) (LVar 1)) (pcNat (LVar 0)))
  (pLift (LVar 0) (LMax (LVar 1) (LVar 0)) (pcNat (LVar 0)))
  (pSort (LMax (LVar 0) (LVar 1))).
Proof.
  apply pconvtm_lift_gapb; [vm_compute; reflexivity |].
  apply pconvtm_inst; [exact (ptm_cNat _ _ _ _ (pwf_nil _ _ pwfNil)) |].
  intros s _; split; reflexivity.
Qed.
