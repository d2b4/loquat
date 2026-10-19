(** Completeness of algorithmic typing of D2-W: a declarative
    type is an algorithmic one, and a declaratively typed term infers a
    type convertible to its type and checks against it. Types of a term
    are unique up to conversion.

    Source: Written here, following LogRel-Coq (Adjedj,
    Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à la Coq,
    CPP 2024), at commit 9ca549d: theories/Decidability.v, which takes
    the instances of theories/TypingProperties/LogRelConsequences.v
    for the algorithmic instance, and type_uniqueness at the end of
    theories/Algorithmic/AlgorithmicTypingProperties.v, adapted.

    System: MLTTSigmaId_WeakJ. Layer: algorithms.
    Dependencies: MLTTSigmaId_WeakJ.Syntax.All, MLTTSigmaId_WeakJ.GenericAll,
    MLTTSigmaId_WeakJ.DeclarativeTyping, MLTTSigmaId_WeakJ.DeclarativeInstances,
    MLTTSigmaId_WeakJ.AlgorithmicJudgments, MLTTSigmaId_WeakJ.AlgorithmicInstances,
    MLTTSigmaId_WeakJ.TypingProperties.PropertiesDefinition,
    MLTTSigmaId_WeakJ.TypingProperties.DeclarativeInstance,
    MLTTSigmaId_WeakJ.TypingProperties.Substitution,
    MLTTSigmaId_WeakJ.TypingProperties.TypeConstructors,
    MLTTSigmaId_WeakJ.Algorithmic.BundledInstances,
    MLTTSigmaId_WeakJ.Algorithmic.IntermediateInstance,
    MLTTSigmaId_WeakJ.Algorithmic.ConvCompleteness,
    MLTTSigmaId_WeakJ.Algorithmic.TypingWeakening,
    MLTTSigmaId_WeakJ.Algorithmic.AlgorithmicInstance.

    License: MIT; type_uniqueness adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll DeclarativeTyping
  DeclarativeInstances AlgorithmicJudgments AlgorithmicInstances.
From Loquat.MLTTSigmaId_WeakJ.TypingProperties Require Import PropertiesDefinition
  DeclarativeInstance Substitution TypeConstructors.
From Loquat.MLTTSigmaId_WeakJ.Algorithmic Require Import BundledInstances
  IntermediateInstance ConvCompleteness TypingWeakening AlgorithmicInstance.

Import DeclarativeTypingProperties AlgorithmicTypedConvData
  AlgorithmicTypingData BundledTypingData IntermediateTypingProperties.

(** ** The algorithmic instance, closed *)

(** Declarative conversion implies algorithmic conversion, by the
    fundamental lemma at the intermediate instance; with it, the
    algorithmic bundle is an instance of the generic interface. *)

#[local] Instance ConvImpliesAlg : ConvImplies de al :=
  ConvImplies_BundleInt
    (i := ConvImpliesLogRel (ta := bni)).

Definition AlgorithmicTypingClosed : GenericTypingProperties bn _ _ _ _ _ _ _ _ :=
  AlgorithmicTypingProperties.AlgorithmicTypingProperties.

(** Declarative typing implies typing at the algorithmic instance, by
    the fundamental lemma there. *)
Corollary bn_typing_complete : TypingImplies de bn.
Proof.
  exact (@TypingImpliesLogRel bn _ _ _ _ _ _ _ _ AlgorithmicTypingClosed).
Qed.

(** ** Completeness of algorithmic typing *)

Corollary algo_wf_ty_complete_closed Γ A :
  [Γ |-[de] A] -> [Γ |-[al] A].
Proof.
  intros [? HA]%(ty_compl (TypingImplies := bn_typing_complete)).
  exact HA.
Qed.

Corollary algo_infer_complete_closed Γ A t :
  [Γ |-[de] t : A] ->
  ∑ A', [Γ |-[al] t ▹ A'] × [Γ |-[de] A' ≅ A].
Proof.
  intros [? A' Hinf Hconv]%(tm_compl (TypingImplies := bn_typing_complete)).
  now exists A'.
Qed.

Corollary algo_check_complete_closed Γ A t :
  [Γ |-[de] t : A] -> [Γ |-[al] t ◃ A].
Proof.
  intros (A'&Hinf&Hconv)%algo_infer_complete_closed.
  econstructor ; tea.
  now eapply algo_conv_ty_complete_closed.
Qed.

(** ** Uniqueness of types *)

Lemma type_uniqueness Γ A A' t :
  [Γ |-[de] t : A] ->
  [Γ |-[de] t : A'] ->
  [Γ |-[de] A ≅ A'].
Proof.
  intros (T&Hinf&HT)%algo_infer_complete_closed
    (T'&Hinf'&HT')%algo_infer_complete_closed.
  eapply algo_typing_det in Hinf.
  2: eassumption.
  subst.
  etransitivity ; tea.
  now symmetry.
Qed.
