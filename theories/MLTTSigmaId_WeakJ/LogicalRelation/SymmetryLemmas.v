(** Symmetry of the logical relation of D2-W, one type former at a time:
    the record [sym] packing a symmetric witness, and its proofs for Π
    and Σ types, neutral types, natural numbers and identity types.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Symmetry.v at commit 9ca549d, its section
    SymLemmas; the rest of that file is in
    MLTTSigmaId_WeakJ.LogicalRelation.Symmetry. The lemmas are generic over the
    terms and come from LibLogRel.LogRelSymmetryLemmas and
    LibLogRel.LogRelSymmetrySigId, which this file re-exports; symLRΣ and symLRId, headline theorems, are restated here
    and proved by the library's.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId_WeakJ.Syntax.All, MLTTSigmaId_WeakJ.GenericAll,
    LibLogRel.NotationsLogRel, MLTTSigmaId_WeakJ.LogicalRelation,
    MLTTSigmaId_WeakJ.LogicalRelation.Inversion, .Irrelevance,
    LibLogRel.LogRelSymmetryLemmas, LibLogRel.LogRelSymmetrySigId,
    Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Inversion Irrelevance.
From Loquat.LibLogRel Require Export LogRelSymmetryLemmas LogRelSymmetrySigId.

Set Universe Polymorphism.

(** The lemmas are generic over the terms and come from
    LibLogRel.LogRelSymmetryLemmas and LibLogRel.LogRelSymmetrySigId,
    which this file re-exports; symLRΣ and symLRId, headline theorems,
    are stated here for this system's logical relation. *)

Section Symmetry.
  Context `{GenericTypingProperties}.

  Universe i j k l v.

  Section SymΣ.
    Context {Γ l A A'} (ΣA : [Γ ||-Σ<l> A ≅ A'])
      (ihdom: forall (Δ : context) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ]), sym@{i j k l v} (PolyRed.shpRed ΣA ρ h))
      (ihcod: forall (Δ : context) (a b : term) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ])
        (ha : [PolyRed.shpRed ΣA ρ h | Δ ||- a ≅ b : _]), sym@{i j k l v} (PolyRed.posRed ΣA ρ h ha)).

    Definition symLRΣ : sym@{i j k l v} (LRSig' ΣA).
    Proof. exact (LogRelSymmetrySigId.symLRΣ ΣA ihdom ihcod). Qed.
  End SymΣ.

  Section SymId.
  Context {Γ l A B} (IA: [Γ ||-Id< l > A ≅ B]) (ihdom:  sym@{i j k l v} (IdRedTy.tyRed IA)).

  Lemma symLRId : sym@{i j k l v} (LRId' IA).
  Proof. exact (LogRelSymmetrySigId.symLRId IA ihdom). Qed.

  End SymId.

End Symmetry.
