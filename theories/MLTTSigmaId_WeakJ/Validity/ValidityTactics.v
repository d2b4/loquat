(** A tactic for validity in D2-W: it closes a goal of valid
    context, type or term equality from the validity hypotheses, by the
    PER tactic and irrelevance.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/ValidityTactics.v at commit 9ca549d, up to its
    module Examples. The tactic and its definitions are generic over the
    terms and come from LibLogRel.ValidityTactics, which this file
    re-exports; the instances of packed validity that the tactic
    resolves are local there, and declared here.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: LibLogRel.Utils, LibLogRel.PackedPER, LibLogRel.PERTacticsUF,
    LibLogRel.PERTactics, MLTTSigmaId_WeakJ.Syntax.All, MLTTSigmaId_WeakJ.GenericAll,
    LibLogRel.NotationsLogRel, MLTTSigmaId_WeakJ.LogicalRelation,
    MLTTSigmaId_WeakJ.LogicalRelation.Properties, MLTTSigmaId_WeakJ.Validity.Validity,
    .Induction, .Irrelevance, .IrrelevancePER, .Properties, .Escape,
    LibLogRel.ValidityTactics, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.LibLogRel Require Import Utils PackedPER PERTacticsUF PERTactics.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Properties.
From Loquat.MLTTSigmaId_WeakJ.Validity Require Import Validity Induction Irrelevance IrrelevancePER
  Properties Escape.

From Loquat.LibLogRel Require Export ValidityTactics.

Set Universe Polymorphism.

(** The library's instances are local; this system declares its own. *)

Instance packed_valid_tyPER `{GenericTypingProperties} l : PER (packed_valid_ty l).
Proof. exact (ValidityTactics.packed_valid_tyPER l). Defined. (* data: iperValidTm's type names this instance, which must unfold to the library's *)

Instance iperValidTm `{GenericTypingProperties} l :
  IPER (packed_valid_ty l) (fun _ => term) (fun _ _ VΓA t u => [_ ||-v<l> t ≅ u : _ | dfst VΓA | dsnd VΓA]).
Proof. exact (ValidityTactics.iperValidTm l). Defined. (* data: a witness in Type; matches and projections on it reduce *)

Instance packed_valid_tmPER `{GenericTypingProperties} l : PER (packed_valid_tm l).
Proof. exact (ValidityTactics.packed_valid_tmPER l). Qed.
