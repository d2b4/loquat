(** Symmetry of the logical relation of D2-W: if A and B are
    reducibly equal then so are B and A, and the two witnesses relate
    the same terms in opposite orders.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Symmetry.v at commit 9ca549d, from symLR_rec
    to the end; its section SymLemmas is in
    MLTTSigmaId_WeakJ.LogicalRelation.SymmetryLemmas. The lemmas are generic
    over the terms and come from LibLogRel.LogRelSymmetry, which this
    file re-exports; symLR, a headline theorem, is restated here and
    proved by the library's.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId_WeakJ.Syntax.All, MLTTSigmaId_WeakJ.GenericAll,
    LibLogRel.NotationsLogRel, MLTTSigmaId_WeakJ.LogicalRelation,
    MLTTSigmaId_WeakJ.LogicalRelation.Inversion, .SymmetryLemmas,
    LibLogRel.LogRelSymmetry,
    Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Inversion.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Export SymmetryLemmas.
From Loquat.LibLogRel Require Export LogRelSymmetry.

Set Universe Polymorphism.

Theorem symLR@{h i j k l v} `{GenericTypingProperties} :
  forall {l Γ  A B} (R : [Γ ||-<l> A ≅ B]), sym@{i j k l v} R.
Proof. intros l Γ A B R; exact (LogRelSymmetry.symLR R). Qed.
