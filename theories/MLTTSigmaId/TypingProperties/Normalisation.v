(** Weak-head normalisation for D2: every well-typed term and
    every well-formed type reduces to a weak-head normal form. The proof
    applies the fundamental lemma at the generic instance whose
    judgments only ask for normalisation.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/LogRelConsequences.v at commit 9ca549d,
    its section Normalisation from _tm_norm, and the instance
    NormalisationLogRel, exported here instead of local.

    System: MLTTSigmaId. Layer: semantic metatheory.
    Dependencies: LibLogRel.Utils, MLTTSigmaId.Syntax.All,
    MLTTSigmaId.GenericAll, LibLogRel.NotationsLogRel,
    MLTTSigmaId.DeclarativeTyping, MLTTSigmaId.DeclarativeInstances,
    MLTTSigmaId.LogicalRelation, MLTTSigmaId.LogicalRelation.Properties,
    MLTTSigmaId.Validity.Validity, MLTTSigmaId.Validity.Escape,
    MLTTSigmaId.Fundamental.Definitions, MLTTSigmaId.Fundamental.Fundamental,
    MLTTSigmaId.TypingProperties.NormalisationDefinition,
    MLTTSigmaId.TypingProperties.PropertiesDefinition,
    MLTTSigmaId.TypingProperties.NormalisationInstance.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTSigmaId.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId Require Import GenericAll DeclarativeTyping
  DeclarativeInstances LogicalRelation.
From Loquat.MLTTSigmaId.LogicalRelation Require Import Properties.
From Loquat.MLTTSigmaId.Validity Require Import Validity Escape.
From Loquat.MLTTSigmaId.Fundamental Require Import Definitions Fundamental.
From Loquat.MLTTSigmaId.TypingProperties Require Import NormalisationDefinition
  PropertiesDefinition NormalisationInstance.

Set Printing Primitive Projection Parameters.

Import DeclarativeTypingData.

Section Normalisation.

  Import NfTyping.

  Corollary _tm_norm {Γ A t} : [Γ |-[de] t : A] -> normalising t.
  Proof.
    intros [?? H%redValidTm]%TermRefl%Fundamental.
    eapply (escapeTm (ta := nf)) in H as (?&?&[]).
    assumption.
  Qed.

  Corollary _ty_norm {Γ A} : [Γ |-[de] A] -> normalising A.
  Proof.
    intros [? H%redValidTy]%TypeRefl%Fundamental.
    eapply (escapeEq (ta := nf)) in H as [].
    assumption.
  Qed.

End Normalisation.

#[export, refine] Instance NormalisationLogRel : Normalisation de := {}.
Proof.
  all: intros ; eauto using _tm_norm, _ty_norm.
Qed.
