(** Symmetry of the logical relation of D2-W: if A and B are reducibly
    equal then so are B and A, and the two witnesses relate the same
    terms in opposite orders; first one type former at a time, through
    the record [sym] packing a symmetric witness, for Π and Σ types,
    neutral types, natural numbers and identity types.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Symmetry.v at commit 9ca549d. The lemmas
    are generic over the terms and come from
    LibLogRel.LogRelSymmetryLemmas, LibLogRel.LogRelSymmetrySigId and
    LibLogRel.LogRelSymmetry, which this file re-exports; symLRΣ,
    symLRId and symLR, headline theorems, are restated here and proved
    by the library's.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Inversion.
From Loquat.LibLogRel Require Export LogRelSymmetryLemmas LogRelSymmetrySigId
  LogRelSymmetry.

Set Universe Polymorphism.

(** ** One type former at a time *)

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

(** ** Every reducible type *)

Theorem symLR@{h i j k l v} `{GenericTypingProperties} :
  forall {l Γ  A B} (R : [Γ ||-<l> A ≅ B]), sym@{i j k l v} R.
Proof. intros l Γ A B R; exact (LogRelSymmetry.symLR R). Qed.
