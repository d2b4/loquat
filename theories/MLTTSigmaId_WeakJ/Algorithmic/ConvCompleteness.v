(** Completeness of algorithmic conversion of D2-W: declarative
    conversion implies the conversion of any instance of the generic
    typing interface, so in particular bundled algorithmic conversion,
    and between well-formed sides typed algorithmic conversion.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/LogRelConsequences.v at commit 9ca549d,
    its section Completeness. The closed corollaries are written here,
    as the theorems of theories/Decidability.v of the same commit take
    these instances.

    System: MLTTSigmaId_WeakJ. Layer: algorithms.
    Dependencies: LibLogRel.Utils, MLTTSigmaId_WeakJ.Syntax.All,
    MLTTSigmaId_WeakJ.GenericAll, LibLogRel.NotationsLogRel,
    MLTTSigmaId_WeakJ.DeclarativeTyping,
    MLTTSigmaId_WeakJ.DeclarativeInstances, MLTTSigmaId_WeakJ.LogicalRelation,
    MLTTSigmaId_WeakJ.LogicalRelation.Properties,
    MLTTSigmaId_WeakJ.Validity.Validity, MLTTSigmaId_WeakJ.Validity.Escape,
    MLTTSigmaId_WeakJ.Fundamental.Definitions,
    MLTTSigmaId_WeakJ.Fundamental.Fundamental,
    MLTTSigmaId_WeakJ.AlgorithmicJudgments,
    MLTTSigmaId_WeakJ.AlgorithmicInstances,
    MLTTSigmaId_WeakJ.TypingProperties.PropertiesDefinition,
    MLTTSigmaId_WeakJ.TypingProperties.DeclarativeInstance,
    MLTTSigmaId_WeakJ.TypingProperties.Substitution,
    MLTTSigmaId_WeakJ.TypingProperties.TypeConstructors,
    MLTTSigmaId_WeakJ.Algorithmic.BundledInstances,
    MLTTSigmaId_WeakJ.Algorithmic.IntermediateInstance.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll DeclarativeTyping
  DeclarativeInstances LogicalRelation AlgorithmicJudgments
  AlgorithmicInstances.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Properties.
From Loquat.MLTTSigmaId_WeakJ.Validity Require Import Validity Escape.
From Loquat.MLTTSigmaId_WeakJ.Fundamental Require Import Definitions Fundamental.
From Loquat.MLTTSigmaId_WeakJ.TypingProperties Require Import PropertiesDefinition
  DeclarativeInstance Substitution TypeConstructors.
From Loquat.MLTTSigmaId_WeakJ.Algorithmic Require Import BundledInstances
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

Corollary algo_conv_ty_complete_closed Γ A B :
  [Γ |-[de] A ≅ B] -> [Γ |-[al] A ≅ B].
Proof. apply ty_conv_compl. Qed.

Corollary algo_conv_tm_complete_closed Γ A t u :
  [Γ |-[de] t ≅ u : A] -> [Γ |-[al] t ≅ u : A].
Proof. apply tm_conv_compl. Qed.
