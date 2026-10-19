(** Weak-head normalisation for the MLTT core: every well-typed term and
    every well-formed type reduces to a weak-head normal form. The proof
    applies the fundamental lemma at the generic instance whose
    judgments only ask for normalisation.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/LogRelConsequences.v at commit 9ca549d,
    its section Normalisation from _tm_norm, and the instance
    NormalisationLogRel, exported here instead of local.

    System: MLTT. Layer: semantic metatheory.
    Dependencies: LibLogRel.Utils, MLTT.Syntax.All, MLTT.GenericAll,
    LibLogRel.NotationsLogRel, MLTT.DeclarativeTyping,
    MLTT.DeclarativeInstances, MLTT.LogicalRelation,
    MLTT.LogicalRelation.Properties, MLTT.Validity.Validity,
    MLTT.Validity.Escape, MLTT.Fundamental.Definitions,
    MLTT.Fundamental.Fundamental,
    MLTT.TypingProperties.NormalisationDefinition,
    MLTT.TypingProperties.PropertiesDefinition,
    MLTT.TypingProperties.NormalisationInstance.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTT.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTT Require Import GenericAll DeclarativeTyping
  DeclarativeInstances LogicalRelation.
From Loquat.MLTT.LogicalRelation Require Import Properties.
From Loquat.MLTT.Validity Require Import Validity Escape.
From Loquat.MLTT.Fundamental Require Import Definitions Fundamental.
From Loquat.MLTT.TypingProperties Require Import NormalisationDefinition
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
