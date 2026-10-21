(** Consequences of symmetry and transitivity for the logical relation of
    D2-W: reducibility of types and of terms are partial
    equivalence relations, and the irrelevance lemmas they give.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Transitivity.v at commit 9ca549d, from
    perLRTy to the end.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: LibLogRel.PackedPER, MLTTSigmaId_WeakJ.Syntax.All,
    MLTTSigmaId_WeakJ.GenericAll, LibLogRel.NotationsLogRel,
    MLTTSigmaId_WeakJ.LogicalRelation,
    MLTTSigmaId_WeakJ.LogicalRelation.Induction, .Escape, .Irrelevance,
    .Symmetry, .Inversion, .TransitivityLemmas, .Transitivity,
    LibLogRel.LogRelTransitivityConsequences, Stdlib.

    The lemmas are generic over the terms and come from
    LibLogRel.LogRelTransitivityConsequences, which this file re-exports;
    the instances and perLRTm, a headline theorem, are stated here for
    this system's logical relation.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import PackedPER.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Induction Escape Irrelevance Symmetry
  Inversion
  TransitivityLemmas Transitivity.
From Loquat.LibLogRel Require Export LogRelTransitivityConsequences.

Set Universe Polymorphism.

(** The library's lemmas need the laws of the heads of types, so the
    files that use them get the instance from here. *)
#[export] Existing Instance TypeHeadLaws_term.

Instance perLRTy `{GenericTypingProperties} {Γ l} : PER (LRAdequate Γ (LogRel l)).
Proof. exact LogRelTransitivityConsequences.perLRTy. Defined. (* data: a witness in Type; matches and projections on it reduce *)

Instance perLRTm `{GenericTypingProperties} {Γ l A B} (RAB : [Γ ||-<l> A ≅ B]) :
  PER (RAB.(LRPack.eqTm)).
Proof. exact (LogRelTransitivityConsequences.perLRTm RAB). Qed.

Instance iperLRTm `{GenericTypingProperties} {Γ l} :
  IPER (LRAdequate Γ (LogRel l)) (fun _ => term) (fun _ _ RA => RA.(LRPack.eqTm)).
Proof. exact LogRelTransitivityConsequences.iperLRTm. Qed.
