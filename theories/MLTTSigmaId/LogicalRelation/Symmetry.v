(** Symmetry of the logical relation of D2: if A and B are
    reducibly equal then so are B and A, and the two witnesses relate
    the same terms in opposite orders.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Symmetry.v at commit 9ca549d, from symLR_rec
    to the end; its section SymLemmas is in
    MLTTSigmaId.LogicalRelation.SymmetryLemmas. The lemmas are generic
    over the terms and come from LibLogRel.LogRelSymmetry, which this
    file re-exports; symLR, a headline theorem, is restated here and
    proved by the library's.

    System: MLTTSigmaId. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId.Syntax.All, MLTTSigmaId.GenericAll,
    LibLogRel.NotationsLogRel, MLTTSigmaId.LogicalRelation,
    MLTTSigmaId.LogicalRelation.Inversion, .SymmetryLemmas,
    LibLogRel.LogRelSymmetry,
    Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTSigmaId.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId Require Import GenericAll LogicalRelation.
From Loquat.MLTTSigmaId.LogicalRelation Require Import Inversion.
From Loquat.MLTTSigmaId.LogicalRelation Require Export SymmetryLemmas.
From Loquat.LibLogRel Require Export LogRelSymmetry.

Set Universe Polymorphism.

Theorem symLR@{h i j k l v} `{GenericTypingProperties} :
  forall {l Γ  A B} (R : [Γ ||-<l> A ≅ B]), sym@{i j k l v} R.
Proof. intros l Γ A B R; exact (LogRelSymmetry.symLR R). Qed.
