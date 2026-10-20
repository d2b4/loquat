(** Completeness of algorithmic conversion of the MLTT core: declarative
    conversion implies the conversion of any instance of the generic
    typing interface, so in particular bundled algorithmic conversion,
    and between well-formed sides typed algorithmic conversion.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/LogRelConsequences.v at commit 9ca549d,
    its section Completeness. The closed corollaries are written here,
    as the theorems of theories/Decidability.v of the same commit take
    these instances.

    System: MLTT. Layer: algorithms.
    Dependencies: LibLogRel.Utils, MLTT.Syntax.All, MLTT.GenericAll,
    LibLogRel.NotationsLogRel, MLTT.DeclarativeTyping,
    MLTT.DeclarativeInstances, MLTT.LogicalRelation,
    MLTT.LogicalRelation.Properties, MLTT.Validity.Validity,
    MLTT.Validity.Escape, MLTT.Fundamental.Definitions,
    MLTT.Fundamental.Fundamental, MLTT.AlgorithmicJudgments,
    MLTT.AlgorithmicInstances,
    MLTT.TypingProperties.PropertiesDefinition,
    MLTT.TypingProperties.DeclarativeInstance,
    MLTT.TypingProperties.Substitution,
    MLTT.TypingProperties.TypeConstructors,
    MLTT.Algorithmic.BundledInstances,
    MLTT.Algorithmic.IntermediateInstance.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTT.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTT Require Import GenericAll DeclarativeTyping
  DeclarativeInstances LogicalRelation AlgorithmicJudgments
  AlgorithmicInstances.
From Loquat.MLTT.LogicalRelation Require Import Properties.
From Loquat.MLTT.Validity Require Import Validity Escape.
From Loquat.MLTT.Fundamental Require Import Definitions Fundamental.
From Loquat.MLTT.TypingProperties Require Import PropertiesDefinition
  DeclarativeInstance Substitution TypeConstructors.
From Loquat.MLTT.Algorithmic Require Import BundledInstances
  IntermediateInstance.

Set Printing Primitive Projection Parameters.

Import DeclarativeTypingData.

(** ** Completeness *)

Section Completeness.

  Context `{ta : tag}
  `{!WfContext ta} `{!WfType ta} `{!Typing ta}
  `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
  `{!RedType ta} `{!RedTerm ta}
  `{!GenericTypingProperties ta _ _ _ _ _ _ _ _}.

  #[local, refine] Instance ConvImpliesLogRel : ConvImplies de ta := {}.
  Proof.
    - now intros * [HΓ ?%redValidTy%(escapeEq (ta := ta))]%Fundamental.
    - now intros * [HΓ ? ?%redValidTm%(escapeTm (ta := ta)) ]%Fundamental.
  Qed.

  #[local, refine] Instance TypingImpliesLogRel : TypingImplies de ta := {}.
  Proof.
    - now intros * [HΓ ?%redValidTy%(escapeTy (ta := ta))]%Fundamental.
    - now intros * [_ _ ?%redValidTm%escapeTm]%(Fundamental (ta := ta)).
  Qed.

End Completeness.

(** ** Completeness of algorithmic conversion *)

Import DeclarativeTypingProperties AlgorithmicTypedConvData
  BundledTypingData IntermediateTypingProperties.

#[local] Existing Instance ConvImpliesLogRel.

(** Declarative conversion implies conversion at the intermediate
    instance, whose conversion is bundled algorithmic conversion. *)
Corollary bni_conv_complete :
  ConvImplies de bni.
Proof. exact _. Qed.

(** Declarative conversion implies algorithmic conversion, through the
    intermediate instance. *)
#[local] Instance ConvImpliesAlg : ConvImplies de al :=
  BundledIntermediateData.ConvImplies_BundleInt (i := bni_conv_complete).

Corollary algo_conv_ty_complete_closed Γ A B :
  [Γ |-[de] A ≅ B] -> [Γ |-[al] A ≅ B].
Proof. apply ty_conv_compl. Qed.

Corollary algo_conv_tm_complete_closed Γ A t u :
  [Γ |-[de] t ≅ u : A] -> [Γ |-[al] t ≅ u : A].
Proof. apply tm_conv_compl. Qed.
