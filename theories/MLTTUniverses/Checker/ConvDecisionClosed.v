(** Decision of conversion in D3 for well-typed sides: typed
    algorithmic conversion, and with its soundness and completeness
    declarative conversion. Declarative derivations of D3 come from its
    logical relation in [Prop], so the declarative decision is of the
    [inhabited] judgment.

    Source: Adapted from MLTTSigmaId.Checker.ConvDecisionClosed, which
    follows LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard, Pédrot and
    Pujet, Martin-Löf à la Coq, CPP 2024), at commit 9ca549d:
    theories/Decidability.v, which combines termination, soundness and
    completeness in the same way for type checking.

    System: MLTTUniverses. Layer: algorithms.
    Dependencies: MLTTUniverses.Syntax.All, MLTTUniverses.GenericAll,
    MLTTUniverses.DeclarativeTyping, MLTTUniverses.DeclarativeInstances,
    MLTTUniverses.AlgorithmicJudgments,
    MLTTUniverses.AlgorithmicInstances,
    MLTTUniverses.Algorithmic.ConvSoundness,
    MLTTUniverses.Algorithmic.ConvCompleteness,
    MLTTUniverses.Checker.DeepNormType,
    MLTTUniverses.Checker.DecisionBasics,
    MLTTUniverses.Checker.ConvDecision.

    License: MIT; follows LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTUniverses.Syntax Require Import All.
From Loquat.MLTTUniverses Require Import GenericAll DeclarativeTyping
  DeclarativeInstances AlgorithmicJudgments AlgorithmicInstances.
From Loquat.MLTTUniverses.Algorithmic Require Import ConvSoundness
  ConvCompleteness.
From Loquat.MLTTUniverses.Checker Require Import DeepNormType
  DecisionBasics ConvDecision.

Import DeclarativeTypingData AlgorithmicTypedConvData.

(** ** Decisions for well-typed sides *)

(** Every well-formed type and well-typed term deeply normalises, so
    the decision applies to them. *)

Definition algo_conv_ty_dec Γ A B :
  [Γ |-[de] A] -> [Γ |-[de] B] -> dec ([Γ |-[al] A ≅ B]).
Proof.
  intros HA HB.
  exact (fst (snd (snd (snd (snd _conv_dec)))) _ _ (dnorm_ty_complete_type HA)
    B (inhabits HA) (inhabits HB)).
Defined. (* computes: a decider, run by reduction *)

Definition algo_conv_tm_dec Γ A t u :
  [Γ |-[de] t : A] -> [Γ |-[de] u : A] -> dec ([Γ |-[al] t ≅ u : A]).
Proof.
  intros Ht Hu.
  exact (fst _conv_dec _ _ _ (dnorm_tm_complete_type Ht)
    u (inhabits Ht) (inhabits Hu)).
Defined. (* computes: a decider, run by reduction *)

(** With soundness and completeness of algorithmic conversion,
    declarative conversion between well-formed types, and between
    terms of a type, is decidable. *)

Definition conv_ty_dec Γ A B :
  [Γ |-[de] A] -> [Γ |-[de] B] -> dec (inhabited ([Γ |-[de] A ≅ B])).
Proof.
  intros HA HB.
  destruct (algo_conv_ty_dec Γ A B HA HB) as [Hc|Hc].
  - left; exact (algo_conv_sound_ty _ _ _ HA HB Hc).
  - right; intros [Hc']; destruct (algo_conv_ty_complete Hc') as [c]; exact (Hc c).
Defined. (* computes: a decider, run by reduction *)

Definition conv_tm_dec Γ A t u :
  [Γ |-[de] t : A] -> [Γ |-[de] u : A] -> dec (inhabited ([Γ |-[de] t ≅ u : A])).
Proof.
  intros Ht Hu.
  destruct (algo_conv_tm_dec Γ A t u Ht Hu) as [Hc|Hc].
  - left; exact (algo_conv_sound_tm _ _ _ _ Ht Hu Hc).
  - right; intros [Hc']; destruct (algo_conv_tm_complete Hc') as [c]; exact (Hc c).
Defined. (* computes: a decider, run by reduction *)
