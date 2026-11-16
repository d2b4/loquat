(** Reflection for the logical relation of D2-W: well-typed
    neutral terms related by neutral conversion are reducibly equal at
    every reducible type, and in particular so is the last variable.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Neutral.v at commit 9ca549d, from
    reflect_Nat to the end; the lemmas before it are in
    MLTTSigmaId_WeakJ.LogicalRelation.NeutralLemmas. The lemmas are generic over
    the terms and come from LibLogRel.LogRelNeutral, which this file
    re-exports; reflect_Id and reflectLR, headline theorems, are restated
    here and proved by the library's.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import TransitivityConsequences.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Export NeutralLemmas.
From Loquat.LibLogRel Require Export LogRelNeutral.

Set Universe Polymorphism.

(** The lemmas are generic over the terms and come from
    LibLogRel.LogRelNeutral, which this file re-exports; reflect_Id and
    reflectLR, headline theorems, are stated here for this system's
    logical relation. *)

Theorem reflect_Id `{GenericTypingProperties} {l Γ A B}
  (IA : [Γ ||-Id<l> A ≅ B]) : reflect (LRId' IA).
Proof. exact (LogRelNeutral.reflect_Id IA). Qed.

Theorem reflectLR `{GenericTypingProperties} {l Γ A B}
  (RA : [Γ ||-<l> A ≅ B]) : reflect RA.
Proof. exact (LogRelNeutral.reflectLR RA). Qed.
