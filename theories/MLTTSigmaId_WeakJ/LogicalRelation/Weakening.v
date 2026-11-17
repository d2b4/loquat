(** Stability of the logical relation of D2-W under weakening: a
    reducible type stays reducible in every larger context, and so do
    its reducible terms; first one type former at a time, through the
    record [kripke] packing the weakenings of a witness.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Weakening.v at commit 9ca549d.

    The lemmas are generic over the terms and come from
    LibLogRel.LogRelWeakeningLemmas, LibLogRel.LogRelWeakeningLemmasSigId
    and LibLogRel.LogRelWeakening, which this file re-exports; wkLRΣ
    and wkLR, headline theorems, are stated here for this system's
    logical relation.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import TransitivityConsequences.
From Loquat.LibLogRel Require Export LogRelWeakeningLemmas
  LogRelWeakeningLemmasSigId LogRelWeakening.

Set Universe Polymorphism.

Lemma wkLRΣ `{GenericTypingProperties} {Γ l A B} (ΣA : [Γ ||-Σ< l > A ≅ B]) :
  kripke (LRSig' ΣA).
Proof. exact (LogRelWeakeningLemmasSigId.wkLRΣ ΣA). Qed.

Theorem wkLR@{i j k l} `{GenericTypingProperties} {l} : wkStmt@{i j k l} l.
Proof. exact LogRelWeakening.wkLR. Qed.
