(** Stability of the logical relation of D2-W under weakening:
    a reducible type stays reducible in every larger context, and so do
    its reducible terms.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Weakening.v at commit 9ca549d, from
    wkLR_rec to the end; the lemmas before it are in
    MLTTSigmaId_WeakJ.LogicalRelation.WeakeningLemmas.

    The lemmas are generic over the terms and come from
    LibLogRel.LogRelWeakening, which this file re-exports with
    MLTTSigmaId_WeakJ.LogicalRelation.WeakeningLemmas; wkLR, a headline
    theorem, is stated here for this system's logical relation.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId_WeakJ.Syntax.All, MLTTSigmaId_WeakJ.GenericAll,
    LibLogRel.NotationsLogRel, MLTTSigmaId_WeakJ.LogicalRelation,
    MLTTSigmaId_WeakJ.LogicalRelation.Induction, .Escape, .Irrelevance, .Symmetry,
    .Transitivity, .TransitivityConsequences,
    MLTTSigmaId_WeakJ.LogicalRelation.WeakeningLemmas, LibLogRel.LogRelWeakening.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Induction Escape Irrelevance Symmetry
  Transitivity TransitivityConsequences.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Export WeakeningLemmas.
From Loquat.LibLogRel Require Export LogRelWeakening.

Set Universe Polymorphism.

Theorem wkLR@{i j k l} `{GenericTypingProperties} {l} : wkStmt@{i j k l} l.
Proof. exact LogRelWeakening.wkLR. Qed.
