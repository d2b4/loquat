(** Reflection for the logical relation of D2-W: well-typed
    neutral terms related by neutral conversion are reducibly equal at
    every reducible type, and in particular so is the last variable.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Neutral.v at commit 9ca549d, from
    reflect_Nat to the end; the lemmas before it are in
    MLTTSigmaId_WeakJ.LogicalRelation.NeutralLemmas. The lemmas are generic over
    the terms and come from LibLogRel.LogRelNeutral, which this file
    re-exports; reflect_Id and reflectLR, headline theorems, and var0conv
    and var0, at this system's variables, are restated here and proved by
    the library's.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId_WeakJ.Syntax.All, MLTTSigmaId_WeakJ.GenericAll,
    LibLogRel.NotationsLogRel, MLTTSigmaId_WeakJ.LogicalRelation,
    MLTTSigmaId_WeakJ.LogicalRelation.TransitivityConsequences, .NeutralLemmas,
    LibLogRel.LogRelNeutral, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import TransitivityConsequences.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Export NeutralLemmas.
From Loquat.LibLogRel Require Export LogRelNeutral.

Set Universe Polymorphism.

(** The lemmas are generic over the terms and come from
    LibLogRel.LogRelNeutral, which this file re-exports; reflect_Id and
    reflectLR, headline theorems, are stated here for this system's
    logical relation, and var0conv and var0 at tRel 0, so that eapply
    meets the variable rather than the library's Rel 0, which it would
    unify with the head of a substitution. *)

Theorem reflect_Id `{GenericTypingProperties} {l Γ A B}
  (IA : [Γ ||-Id<l> A ≅ B]) : reflect (LRId' IA).
Proof. exact (LogRelNeutral.reflect_Id IA). Qed.

Theorem reflectLR `{GenericTypingProperties} {l Γ A B}
  (RA : [Γ ||-<l> A ≅ B]) : reflect RA.
Proof. exact (LogRelNeutral.reflectLR RA). Qed.

Lemma var0conv `{GenericTypingProperties} {l Γ A A' B'}
  (RA : [Γ ,, A ||-<l> A' ≅ B']) :
  [Γ,, A |- A⟨↑⟩ ≅ A'] ->
  [Γ |- A] ->
  [Γ ,, A ||-<l> tRel 0 : A' | RA].
Proof. exact (LogRelNeutral.var0conv RA). Qed.

Lemma var0 `{GenericTypingProperties} {l Γ A A' B'}
  (RA : [Γ ,, A ||-<l> A' ≅ B']) :
  A⟨↑⟩ = A' ->
  [Γ |- A] ->
  [Γ ,, A ||-<l> tRel 0 : A' | RA].
Proof. exact (LogRelNeutral.var0 RA). Qed.
