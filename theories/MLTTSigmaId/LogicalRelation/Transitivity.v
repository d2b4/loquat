(** Transitivity of the logical relation of D2: reducible
    equality of types composes, and the composite witness relates the
    composite of related terms.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Transitivity.v at commit 9ca549d, from the
    end of section TransitivityLemmas to transLR. The lemmas are generic
    over the terms and come from LibLogRel.LogRelTransitivity, which this
    file re-exports; transLR, a headline theorem, is restated here and
    proved by the library's.

    System: MLTTSigmaId. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId.Syntax.All, MLTTSigmaId.GenericAll,
    LibLogRel.NotationsLogRel, MLTTSigmaId.LogicalRelation,
    MLTTSigmaId.LogicalRelation.Inversion, .TransitivityLemmas,
    .TransitivityLemmasSigId,
    LibLogRel.LogRelTransitivity, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTSigmaId.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId Require Import GenericAll LogicalRelation.
From Loquat.MLTTSigmaId.LogicalRelation Require Import Inversion.
From Loquat.MLTTSigmaId.LogicalRelation Require Export TransitivityLemmas
  TransitivityLemmasSigId.
From Loquat.LibLogRel Require Export LogRelTransitivity.

Set Universe Polymorphism.

Theorem transLR@{h i j k l h' i' j' k' l' v} `{GenericTypingProperties} {Γ l1 l2 A B C}
  (RAB : [Γ ||-<l1> A ≅ B]) (RBC : [Γ ||-<l2> B ≅ C]) :
  trans@{i j k l i' j' k' l' v} RAB RBC.
Proof. exact (LogRelTransitivity.transLR RAB RBC). Qed.
