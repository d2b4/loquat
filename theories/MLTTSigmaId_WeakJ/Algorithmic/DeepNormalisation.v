(** Deep normalisation for D2-W: an algorithmic conversion
    derivation is a deep normalisation one, so with completeness of
    algorithmic conversion every well-typed term and every well-formed
    type deeply normalises.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Algorithmic/TypedConvProperties.v at commit 9ca549d, its
    sections AlgoConvNorm and CompleteNormalisation. The closed
    corollaries are written here.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: LibLogRel.Utils, MLTTSigmaId_WeakJ.Syntax.All,
    MLTTSigmaId_WeakJ.GenericAll, MLTTSigmaId_WeakJ.DeclarativeTyping,
    MLTTSigmaId_WeakJ.DeclarativeInstances, MLTTSigmaId_WeakJ.AlgorithmicJudgments,
    MLTTSigmaId_WeakJ.AlgorithmicInstances,
    MLTTSigmaId_WeakJ.TypingProperties.DeepNormDefinition,
    MLTTSigmaId_WeakJ.TypingProperties.PropertiesDefinition,
    MLTTSigmaId_WeakJ.TypingProperties.DeclarativeInstance,
    MLTTSigmaId_WeakJ.TypingProperties.Substitution,
    MLTTSigmaId_WeakJ.TypingProperties.TypeConstructors,
    MLTTSigmaId_WeakJ.Algorithmic.BundledInstances,
    MLTTSigmaId_WeakJ.Algorithmic.IntermediateInstance,
    MLTTSigmaId_WeakJ.Algorithmic.ConvCompleteness.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll DeclarativeTyping
  DeclarativeInstances AlgorithmicJudgments AlgorithmicInstances.
From Loquat.MLTTSigmaId_WeakJ.TypingProperties Require Import DeepNormDefinition
  PropertiesDefinition DeclarativeInstance Substitution TypeConstructors.
From Loquat.MLTTSigmaId_WeakJ.Algorithmic Require Import BundledInstances
  IntermediateInstance ConvCompleteness.

Import DeclarativeTypingProperties AlgorithmicTypedConvData.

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

Section CompleteNormalisation.

  #[refine] Instance CompleteAlgoNormalisation
    `{! ConvImplies de al} :
    DeepNormalisation de := {}.
  Proof.
    - intros * Hty.
      eapply algo_conv_dnorm.
      now eapply TermRefl, tm_conv_compl in Hty.
    - intros * Hty.
      eapply algo_conv_dnorm.
      now eapply TypeRefl, ty_conv_compl in Hty.
  Qed.

End CompleteNormalisation.

Corollary dnorm_tm_closed Γ A t :
  [Γ |-[de] t : A] -> dnorm_tm Γ A t.
Proof.
  intros Hty.
  eapply algo_conv_dnorm.
  now eapply TermRefl, algo_conv_tm_complete_closed in Hty.
Qed.

Corollary dnorm_ty_closed Γ A :
  [Γ |-[de] A] -> dnorm_ty Γ A.
Proof.
  intros Hty.
  eapply algo_conv_dnorm.
  now eapply TypeRefl, algo_conv_ty_complete_closed in Hty.
Qed.
