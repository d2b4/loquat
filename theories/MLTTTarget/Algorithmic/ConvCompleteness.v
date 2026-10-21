(** Completeness of algorithmic conversion of D5: declaratively
    convertible types and terms are convertible by typed algorithmic
    conversion. D5's logical relation is in [Prop], so the conclusions
    are [inhabited].

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/LogRelConsequences.v at commit 9ca549d,
    its section Completeness, as adapted for D2 in
    MLTTSigmaId.Algorithmic.ConvCompleteness. Upstream escapes the
    fundamental lemma at any instance; here it is taken at the
    intermediate tag ai alone, whose conversion is algorithmic.

    The file is D3's MLTTUniverses.Algorithmic.ConvCompleteness.

    System: MLTTTarget. Layer: algorithms.
    Dependencies: LibLogRel.Utils, MLTTTarget.Syntax.All,
    MLTTTarget.GenericAll, MLTTTarget.DeclarativeTyping, MLTTTarget.DeclarativeInstances,
    MLTTTarget.AlgorithmicJudgments,
    MLTTTarget.AlgorithmicInstances,
    MLTTTarget.Validity.Validity, MLTTTarget.Validity.Escape,
    MLTTTarget.Fundamental.Definitions,
    MLTTTarget.Fundamental.Fundamental,
    MLTTTarget.Algorithmic.IntermediateData,
    MLTTTarget.Algorithmic.IntermediateInstance.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll DeclarativeTyping
  DeclarativeInstances AlgorithmicJudgments AlgorithmicInstances.
From Loquat.MLTTTarget.Validity Require Import Validity Escape.
From Loquat.MLTTTarget.Fundamental Require Import Definitions Fundamental.
From Loquat.MLTTTarget.Algorithmic Require Import IntermediateData
  IntermediateInstance.

Import DeclarativeTypingData AlgorithmicTypedConvData IntermediateTypingData
  IntermediateTypingProperties.

(** Declarative conversion implies conversion at ai, by the
    fundamental lemma there. *)
Lemma int_conv_ty_complete {Γ A B} :
  [Γ |-[de] A ≅ B] -> inhabited ([Γ |-[ai] A ≅ B]).
Proof.
  intros h.
  destruct (Fundamental (H := IntermediateTypingProperties))
    as (_ & _ & _ & hfund & _).
  destruct (hfund _ _ _ h) as [l hv].
  destruct (VTyEq_escape hv) as [hc]; exact (inhabits (tyc_wf_conv _ _ _ hc)).
Qed.

Lemma int_conv_tm_complete {Γ A t u} :
  [Γ |-[de] t ≅ u : A] -> inhabited ([Γ |-[ai] t ≅ u : A]).
Proof.
  intros h.
  destruct (Fundamental (H := IntermediateTypingProperties))
    as (_ & _ & _ & _ & hfund).
  destruct (hfund _ _ _ _ h) as [l hv].
  destruct (VTmEq_escape hv) as [hc]; exact (inhabits (tmc_wf_conv _ _ _ _ hc)).
Qed.

(** ** Completeness of algorithmic conversion *)

Theorem algo_conv_ty_complete {Γ A B} :
  [Γ |-[de] A ≅ B] -> inhabited ([Γ |-[al] A ≅ B]).
Proof.
  intros [h]%int_conv_ty_complete; exact (inhabits (int_conv_ty _ _ _ h)).
Qed.

Theorem algo_conv_tm_complete {Γ A t u} :
  [Γ |-[de] t ≅ u : A] -> inhabited ([Γ |-[al] t ≅ u : A]).
Proof.
  intros [h]%int_conv_tm_complete; exact (inhabits (int_conv_tm _ _ _ _ h)).
Qed.
