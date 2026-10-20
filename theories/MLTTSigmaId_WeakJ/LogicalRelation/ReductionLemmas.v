(** Closure of the logical relation of D2-W under weak-head expansion of
    types and terms.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Reduction.v at commit 9ca549d, up to
    redwfSubstTmEq; the rest of that file is in
    MLTTSigmaId_WeakJ.LogicalRelation.Reduction.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId_WeakJ.Syntax.All, MLTTSigmaId_WeakJ.GenericAll,
    LibLogRel.NotationsLogRel, MLTTSigmaId_WeakJ.LogicalRelation,
    MLTTSigmaId_WeakJ.LogicalRelation.Induction, .Inversion, .Escape, .Irrelevance,
    .Transitivity, .TransitivityConsequences,
    LibLogRel.LogRelReductionLemmas.

    The lemmas are generic over the terms and come from
    LibLogRel.LogRelReductionLemmas, which this file re-exports;
    redSubstTmEq, a headline theorem, is stated here for this system's
    logical relation.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Induction Inversion Escape Irrelevance
  Transitivity TransitivityConsequences.
From Loquat.LibLogRel Require Export LogRelReductionLemmas.

Set Universe Polymorphism.

Lemma redSubstTmEq `{GenericTypingProperties} {Γ A A' tl tr ul ur l} (RA : [Γ ||-<l> A ≅ A']) :
  [Γ ||-<l> ul ≅ ur : A | RA] ->
  [Γ |- tl ⤳* ul : A ] ->
  [Γ |- tr ⤳* ur : A' ] ->
  [Γ ||-<l> tl ≅ tr : A | RA].
Proof. exact (LogRelReductionLemmas.redSubstTmEq RA). Qed.
