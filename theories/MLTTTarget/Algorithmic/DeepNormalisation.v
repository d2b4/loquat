(** Deep normalisation for D5: an algorithmic conversion derivation is
    a deep normalisation one, so with completeness of algorithmic
    conversion every well-typed term and every well-formed type deeply
    normalises. Completeness is [inhabited], and so are these.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Algorithmic/TypedConvProperties.v at commit 9ca549d, its
    sections AlgoConvNorm and CompleteNormalisation, as adapted for D2
    in MLTTSigmaId.Algorithmic.DeepNormalisation. The corollaries are
    stated here without upstream's class DeepNormalisation, whose
    fields are not [inhabited].

    The file is D3's MLTTUniverses.Algorithmic.DeepNormalisation.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: LibLogRel.Utils, MLTTTarget.Syntax.All,
    MLTTTarget.GenericAll, MLTTTarget.DeclarativeTyping,
    MLTTTarget.DeclarativeInstances,
    MLTTTarget.AlgorithmicJudgments,
    MLTTTarget.AlgorithmicInstances,
    MLTTTarget.TypingProperties.DeepNormDefinition,
    MLTTTarget.Algorithmic.ConvCompleteness.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll DeclarativeTyping
  DeclarativeInstances AlgorithmicJudgments AlgorithmicInstances.
From Loquat.MLTTTarget.TypingProperties Require Import DeepNormDefinition.
From Loquat.MLTTTarget.Algorithmic Require Import ConvCompleteness.

Import DeclarativeTypingData AlgorithmicTypedConvData.

(** ** Algorithmic conversion implies deep normalisation *)

Section AlgoConvNorm.

  Let PTyEq (Γ : context) (A B : term) := dnorm_ty Γ A.
  Let PTyRedEq (Γ : context) (A B : term) := dnf_ty Γ A.
  Let PNeEq (Γ : context) (A t u : term) := dneu Γ A t.
  Let PNeRedEq (Γ : context) (A t u : term) := dneu_red Γ A t.
  Let PTmEq (Γ : context) (A t u : term) := dnorm_tm Γ A t.
  Let PTmRedEq (Γ : context) (A t u : term) := dnf_tm Γ A t.

  Lemma algo_conv_dnorm :
    AlgoConvInductionConcl PTyEq PTyRedEq PNeEq PNeRedEq PTmEq PTmRedEq.
  Proof.
    subst PTyEq PTyRedEq PNeEq PNeRedEq PTmEq PTmRedEq.
    apply AlgoConvInduction ; cbn.
    all: intros ; now econstructor.
  Qed.

End AlgoConvNorm.

(** ** Completeness gives deep normalisation *)

(** Reflexivity of declarative conversion, made algorithmic by
    completeness, is a deep normalisation derivation. *)

Corollary dnorm_tm_complete {Γ A t} :
  [Γ |-[de] t : A] -> inhabited (dnorm_tm Γ A t).
Proof.
  intros h; destruct (algo_conv_tm_complete (TermRefl h)) as [c].
  constructor; exact (fst (snd (snd (snd (snd algo_conv_dnorm)))) _ _ _ _ c).
Qed.

Corollary dnorm_ty_complete {Γ A} :
  [Γ |-[de] A] -> inhabited (dnorm_ty Γ A).
Proof.
  intros h; destruct (algo_conv_ty_complete (TypeRefl h)) as [c].
  constructor; exact (fst algo_conv_dnorm _ _ _ c).
Qed.
