(** Decision of conversion in D2 for well-typed sides:
    typed algorithmic conversion, and with its soundness and
    completeness declarative conversion.

    Source: Written here, following LogRel-Coq (Adjedj,
    Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à la Coq,
    CPP 2024), at commit 9ca549d: theories/Decidability.v, which
    combines termination, soundness and completeness in the same way
    for type checking.

    System: MLTTSigmaId. Layer: algorithms.
    Dependencies: MLTTSigmaId.Syntax.All, MLTTSigmaId.GenericAll,
    MLTTSigmaId.DeclarativeTyping, MLTTSigmaId.DeclarativeInstances,
    MLTTSigmaId.AlgorithmicJudgments, MLTTSigmaId.AlgorithmicInstances,
    MLTTSigmaId.TypingProperties.DeclarativeInstance,
    MLTTSigmaId.TypingProperties.Substitution,
    MLTTSigmaId.TypingProperties.TypeConstructors,
    MLTTSigmaId.Algorithmic.Soundness,
    MLTTSigmaId.Algorithmic.ConvCompleteness,
    MLTTSigmaId.Algorithmic.DeepNormalisation,
    MLTTSigmaId.Checker.DecisionBasics,
    MLTTSigmaId.Checker.ConvDecision.

    License: MIT; follows LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId.Syntax Require Import All.
From Loquat.MLTTSigmaId Require Import GenericAll DeclarativeTyping
  DeclarativeInstances AlgorithmicJudgments AlgorithmicInstances.
From Loquat.MLTTSigmaId.TypingProperties Require Import DeclarativeInstance
  Substitution TypeConstructors.
From Loquat.MLTTSigmaId.Algorithmic Require Import Soundness ConvCompleteness
  DeepNormalisation.
From Loquat.MLTTSigmaId.Checker Require Import DecisionBasics ConvDecision.

Import DeclarativeTypingProperties AlgorithmicTypedConvData.

(** ** Decisions for well-typed sides *)

(** Every well-formed type and well-typed term deeply normalises, so
    the decision applies to them. *)

Definition algo_conv_ty_dec Γ A B :
  [Γ |-[de] A] -> [Γ |-[de] B] -> dec ([Γ |-[al] A ≅ B]).
Proof.
  intros HA HB.
  eapply _conv_dec ; [now eapply dnorm_ty_closed | now split].
Defined. (* computes: a decider, run by reduction *)

Definition algo_conv_tm_dec Γ A t u :
  [Γ |-[de] t : A] -> [Γ |-[de] u : A] -> dec ([Γ |-[al] t ≅ u : A]).
Proof.
  intros Ht Hu.
  eapply _conv_dec ; [now eapply dnorm_tm_closed | now split].
Defined. (* computes: a decider, run by reduction *)

(** With soundness and completeness of algorithmic conversion,
    declarative conversion between well-formed types, and between
    terms of a type, is decidable. *)

Definition conv_ty_dec_closed Γ A B :
  [Γ |-[de] A] -> [Γ |-[de] B] -> dec ([Γ |-[de] A ≅ B]).
Proof.
  intros HA HB.
  destruct (algo_conv_ty_dec Γ A B HA HB) as [Hc|Hc].
  - left ; now eapply algo_conv_ty_sound_closed.
  - right ; intros Hc'.
    now eapply Hc, algo_conv_ty_complete_closed.
Defined. (* computes: a decider, run by reduction *)

Definition conv_tm_dec_closed Γ A t u :
  [Γ |-[de] t : A] -> [Γ |-[de] u : A] -> dec ([Γ |-[de] t ≅ u : A]).
Proof.
  intros Ht Hu.
  destruct (algo_conv_tm_dec Γ A t u Ht Hu) as [Hc|Hc].
  - left ; now eapply algo_conv_tm_sound_closed.
  - right ; intros Hc'.
    now eapply Hc, algo_conv_tm_complete_closed.
Defined. (* computes: a decider, run by reduction *)
