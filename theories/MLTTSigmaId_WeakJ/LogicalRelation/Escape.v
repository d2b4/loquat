(** Escape for the logical relation of D2-W: reducible types and
    terms are well typed, and reducibly equal ones are convertible.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Escape.v at commit 9ca549d. The lemmas and
    the tactic escape are generic over the terms and come from
    LibLogRel.LogRelEscape, which this file re-exports; escapeTm, a
    headline theorem, is restated here and proved by the library's.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId_WeakJ.Syntax.All, MLTTSigmaId_WeakJ.GenericAll,
    LibLogRel.NotationsLogRel, MLTTSigmaId_WeakJ.LogicalRelation,
    MLTTSigmaId_WeakJ.LogicalRelation.Induction, .Inversion,
    LibLogRel.LogRelEscape, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Induction Inversion.
From Loquat.LibLogRel Require Export LogRelEscape.

Set Universe Polymorphism.

(** Escape is generic over the terms and comes from
    LibLogRel.LogRelEscape, which this file re-exports with the tactic
    escape; escapeTm, a headline theorem, is stated here for this
    system's logical relation. *)

Lemma escapeTm `{GenericTypingProperties} {l Γ A B t u} (lr : [Γ ||-< l > A ≅ B]) :
  [Γ ||-< l > t ≅ u : A | lr ] ->
  [Γ |- t : A] × [Γ |- u : A] × [Γ |- t ≅ u : A].
Proof. apply LogRelEscape.escapeTm. Qed.
