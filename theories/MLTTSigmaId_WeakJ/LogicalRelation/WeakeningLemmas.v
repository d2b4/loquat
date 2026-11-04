(** Stability of the logical relation of D2-W under weakening, one type
    former at a time: the record [kripke] packing the weakenings of a
    witness, and the weakening of each kind of reducible type and of its
    reducible terms.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Weakening.v at commit 9ca549d, up to
    wkNeNfEq; the rest of that file is in
    MLTTSigmaId_WeakJ.LogicalRelation.Weakening.

    The lemmas are generic over the terms and come from
    LibLogRel.LogRelWeakeningLemmas and
    LibLogRel.LogRelWeakeningLemmasSigId, which this file re-exports; wkLRΣ,
    a headline theorem, is stated here for this system's logical
    relation.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId_WeakJ.Syntax.All, MLTTSigmaId_WeakJ.GenericAll,
    LibLogRel.NotationsLogRel, MLTTSigmaId_WeakJ.LogicalRelation,
    MLTTSigmaId_WeakJ.LogicalRelation.Induction, .Escape, .Irrelevance, .Symmetry,
    .Transitivity, .TransitivityConsequences,
    LibLogRel.LogRelWeakeningLemmas, LibLogRel.LogRelWeakeningLemmasSigId.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Induction Escape Irrelevance Symmetry
  Transitivity TransitivityConsequences.
From Loquat.LibLogRel Require Export LogRelWeakeningLemmas
  LogRelWeakeningLemmasSigId.

Set Universe Polymorphism.

Lemma wkLRΣ `{GenericTypingProperties} {Γ l A B} (ΣA : [Γ ||-Σ< l > A ≅ B]) :
  kripke (LRSig' ΣA).
Proof. exact (LogRelWeakeningLemmasSigId.wkLRΣ ΣA). Qed.
