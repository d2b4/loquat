(** Stability of the logical relation of D2 under weakening:
    a reducible type stays reducible in every larger context, and so do
    its reducible terms.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Weakening.v at commit 9ca549d, from
    wkLR_rec to the end; the lemmas before it are in
    MLTTSigmaId.LogicalRelation.WeakeningLemmas.

    The lemmas are generic over the terms and come from
    LibLogRel.LogRelWeakening, which this file re-exports with
    MLTTSigmaId.LogicalRelation.WeakeningLemmas; wkLR, a headline
    theorem, is stated here for this system's logical relation.

    System: MLTTSigmaId. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId.Syntax.All, MLTTSigmaId.GenericAll,
    LibLogRel.NotationsLogRel, MLTTSigmaId.LogicalRelation,
    MLTTSigmaId.LogicalRelation.Induction, .Escape, .Irrelevance, .Symmetry,
    .Transitivity, .TransitivityConsequences,
    MLTTSigmaId.LogicalRelation.WeakeningLemmas, LibLogRel.LogRelWeakening.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId Require Import GenericAll LogicalRelation.
From Loquat.MLTTSigmaId.LogicalRelation Require Import Induction Escape Irrelevance Symmetry
  Transitivity TransitivityConsequences.
From Loquat.MLTTSigmaId.LogicalRelation Require Export WeakeningLemmas.
From Loquat.LibLogRel Require Export LogRelWeakening.

Set Universe Polymorphism.

Theorem wkLR@{i j k l} `{GenericTypingProperties} {l} : wkStmt@{i j k l} l.
Proof. exact LogRelWeakening.wkLR. Qed.
