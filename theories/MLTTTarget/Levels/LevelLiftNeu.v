(** The comparison of lifts of neutral codes by their gaps, at an
    instance (part (l5d2) of docs/plans/d5-levels.md). In D5, lifts of
    two neutral codes that are not themselves lifts are convertible
    only across equal gaps ([lifts_neutral_conv_gap]): algorithmic
    conversion, complete for declarative conversion, compares two
    neutrals by peeling one lift from each side at a time
    ([neu_lifts_gap]). So in D5-Lvl two lifts of codes whose instances
    are such neutrals, convertible at a universe, have equal gaps at
    every assignment meeting the constraints ([plift_neutral_gap]):
    toward the converse of LevelLiftConv.v's [pconvtm_lift_gap], whose
    premises name the two levels of each lift, not only its gap.
    Example: a variable of [U u] lifted to [u + 2] and one of
    [U (u + 1)] lifted to [u + 2] are not convertible
    ([lift_vars_not_conv]).

    Source: Written here, following the plan's part (l5d2), over D5's
    algorithmic conversion (AlgorithmicJudgments.v, its rule
    neuLiftCongAlg) and its completeness (Algorithmic/ConvCompleteness.v).

    System: MLTTTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import DeclarativeInstances AlgorithmicJudgments
  AlgorithmicInstances.
From Loquat.MLTTTarget.Algorithmic Require Import ConvCompleteness.
From Loquat.MLTTTarget.Levels Require Import LevelExpr LevelTerms LevelCtx
  LevelCtxJudgments.

Import DeclarativeTypingData AlgorithmicTypedConvData.

(** * In D5 *)

Lemma whne_lifts n a : whne a -> whne (lifts n a).
Proof. intros H; induction n as [|n IH]; cbn; [exact H | now constructor]. Qed.

(** Two neutrals compared by algorithmic conversion, each a number of
    lifts of a neutral that is not a lift: the numbers agree. *)
Lemma neu_lifts_gap {Γ T n m a a'} : isLift a = false -> isLift a' = false ->
  ConvNeuAlg Γ T (lifts n a) (lifts m a') -> n = m.
Proof.
  intros Ha Ha'; revert m T; induction n as [|n IH]; intros [|m] T H; cbn in H.
  - reflexivity.
  - inversion H; subst; cbn in Ha; discriminate.
  - inversion H; subst; cbn in Ha'; discriminate.
  - inversion H; subst.
    match goal with Hn : ConvNeuRedAlg _ _ _ _ |- _ => inversion Hn; subst end.
    f_equal; eapply IH; eassumption.
Qed.

Theorem lifts_neutral_conv_gap {Γ k n m a a'} : whne a -> whne a' ->
  isLift a = false -> isLift a' = false ->
  [Γ |-[de] lifts n a ≅ lifts m a' : U k] -> n = m.
Proof.
  intros Na Na' Ha Ha' H.
  destruct (algo_conv_tm_complete H) as [Hal].
  pose proof (whne_lifts n a Na) as Nt; pose proof (whne_lifts m a' Na') as Nu.
  remember (lifts n a) as t eqn:Et; remember (lifts m a') as u eqn:Eu.
  inversion Hal as [? ? t' ? u' ? A' HA Ht Hu Hh]; subst.
  apply red_whnf in Ht; [|now constructor]. apply red_whnf in Hu; [|now constructor].
  apply red_whnf in HA; [|now constructor]. subst.
  inversion Hh; subst; [..|eapply (neu_lifts_gap Ha Ha'); eassumption].
  all: match goal with E : _ = lifts _ _ |- _ => rewrite <- E in Nt; inversion Nt end.
Qed.

(** * In D5-Lvl *)

Theorem plift_neutral_gap Σ C Γ e1 e2 e1' e2' a a' e :
  (forall s V, csat s C -> (whne (iat Σ V s Γ a) * (isLift (iat Σ V s Γ a) = false))%type) ->
  (forall s V, csat s C -> (whne (iat Σ V s Γ a') * (isLift (iat Σ V s Γ a') = false))%type) ->
  PConvTerm Σ C Γ (pLift e1 e2 a) (pLift e1' e2' a') (pSort e) ->
  forall s, csat s C -> leval s e2 - leval s e1 = leval s e2' - leval s e1'.
Proof.
  intros Na Na' H s Hs.
  destruct (H s Hs) as (_ & _ & _ & _ & V0 & HV0 & _ & _ & _ & _ & K).
  destruct (K V0 HV0 (fun _ _ h => h)) as [J].
  destruct (Na s V0 Hs) as [N1 L1], (Na' s V0 Hs) as [N2 L2].
  exact (lifts_neutral_conv_gap N1 N2 L1 L2 J).
Qed.

(** * Example: lifts of two variables across different gaps *)

Example lift_vars_not_conv :
  PConvTerm nil nil (pSort (LVar 0) :: pSort (LSucc (LVar 0)) :: nil)
    (pLift (LVar 0) (LSucc (LSucc (LVar 0))) (pRel 0))
    (pLift (LSucc (LVar 0)) (LSucc (LSucc (LVar 0))) (pRel 1))
    (pSort (LSucc (LSucc (LVar 0)))) -> False.
Proof.
  intros H.
  assert (Hs : csat (fun _ => 0) nil) by (intros ? []).
  pose proof (fun Na Na' => plift_neutral_gap _ _ _ _ _ _ _ _ _ _ Na Na' H _ Hs) as E.
  specialize (E (fun _ _ _ => Datatypes.pair whne_tRel eq_refl) (fun _ _ _ => Datatypes.pair whne_tRel eq_refl)).
  cbn in E; discriminate.
Qed.
