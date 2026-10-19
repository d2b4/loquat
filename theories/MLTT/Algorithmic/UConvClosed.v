(** The untyped and typed conversions of the MLTT core agree on
    well-typed terms: between well-formed types, or terms of a common
    type, untyped conversion is typed algorithmic conversion, and it is
    equivalent to declarative conversion.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024) at commit
    9ca549d, whose theories/Algorithmic/UntypedTypedConv.v states these
    implications under the hypotheses that this file discharges.

    System: MLTT. Layer: algorithms.
    Dependencies: LibLogRel.Utils, MLTT.Syntax.All, MLTT.GenericAll,
    MLTT.DeclarativeTyping, MLTT.DeclarativeInstances,
    MLTT.AlgorithmicJudgments, MLTT.AlgorithmicInstances,
    MLTT.UntypedConversion, MLTT.TypingProperties.PropertiesDefinition,
    MLTT.TypingProperties.DeclarativeInstance,
    MLTT.TypingProperties.Substitution,
    MLTT.TypingProperties.TypeConstructors,
    MLTT.TypingProperties.Normalisation,
    MLTT.Algorithmic.BundledInstances, MLTT.Algorithmic.ConvCompleteness,
    MLTT.Algorithmic.UConvSoundness, MLTT.Algorithmic.UConvCompleteness,
    MLTT.Algorithmic.UConvTyped.

    License: MIT; follows LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTT.Syntax Require Import All.
From Loquat.MLTT Require Import GenericAll DeclarativeTyping DeclarativeInstances
  AlgorithmicJudgments AlgorithmicInstances UntypedConversion.
From Loquat.MLTT.TypingProperties Require Import PropertiesDefinition
  DeclarativeInstance Substitution TypeConstructors Normalisation.
From Loquat.MLTT.Algorithmic Require Import BundledInstances ConvCompleteness
  UConvSoundness UConvCompleteness UConvTyped.

Import DeclarativeTypingProperties AlgorithmicTypedConvData.

(** Completeness of algorithmic conversion discharges the hypothesis
    [ConvImplies de al] of [uconv_tconv]. *)
#[local] Instance ConvImpliesAlg : ConvImplies de al :=
  BundledIntermediateData.ConvImplies_BundleInt (i := bni_conv_complete).

(** ** Untyped conversion is typed algorithmic conversion *)

Corollary uconv_ty_tconv_closed Γ A B :
  [Γ |-[de] A] -> [Γ |-[de] B] -> [A ≅ B] -> [Γ |-[al] A ≅ B].
Proof.
  intros HA HB Hc.
  destruct uconv_tconv as [Hconv _].
  now eapply Hconv.
Qed.

Corollary uconv_tm_tconv_closed Γ A t u :
  [Γ |-[de] t : A] -> [Γ |-[de] u : A] -> [t ≅ u] -> [Γ |-[al] t ≅ u : A].
Proof.
  intros Ht Hu Hc.
  destruct uconv_tconv as [Hconv _].
  now eapply Hconv.
Qed.

(** ** Untyped conversion is declarative conversion *)

Corollary uconv_ty_decl_iff Γ A B :
  [Γ |-[de] A] -> [Γ |-[de] B] -> [A ≅ B] <~> [Γ |-[de] A ≅ B].
Proof.
  intros HA HB.
  split.
  - now apply uconv_ty_sound_closed.
  - apply uconv_ty_complete_closed.
Qed.

Corollary uconv_tm_decl_iff Γ A t u :
  [Γ |-[de] t : A] -> [Γ |-[de] u : A] -> [t ≅ u] <~> [Γ |-[de] t ≅ u : A].
Proof.
  intros Ht Hu.
  split.
  - now apply uconv_tm_sound_closed.
  - apply uconv_tm_complete_closed.
Qed.
