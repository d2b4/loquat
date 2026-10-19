(** Irrelevance for the logical relation of D2-W at Σ types and identity
    types: two witnesses that such a type is reducible relate the same
    terms, given irrelevance at their components.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Irrelevance.v at commit 9ca549d, its
    sections IrrΣ and IrrId; the rest of that file is in
    MLTTSigmaId_WeakJ.LogicalRelation.Irrelevance. The lemmas are generic over
    the terms and come from LibLogRel.LogRelIrrelevanceSigId, which this
    file re-exports; irrΣ and irrId, headline theorems, are restated
    here and proved by the library's.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId_WeakJ.Syntax.All, MLTTSigmaId_WeakJ.GenericAll,
    LibLogRel.NotationsLogRel, MLTTSigmaId_WeakJ.LogicalRelation,
    LibLogRel.LogRelIrrelevanceSigId, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll LogicalRelation.
From Loquat.LibLogRel Require Export LogRelIrrelevanceSigId.

Set Universe Polymorphism.

(** The lemmas are generic over the terms and come from
    LibLogRel.LogRelIrrelevanceSigId, which this file re-exports; irrΣ
    and irrId, headline theorems, are stated here for this system's
    logical relation. *)

Section IrrelevanceSigId.
  Context `{GenericTypingProperties}.

  Universe v.
  Notation "A <≈> B" := (prod@{v v} (A -> B) (B -> A)) (at level 90).

  Universe i j k l i' j' k' l'.

  (** The unfolded form of [Irrelevance.irr]. *)
  Let irr {Γ l1 l2 A B1 B2} (RA1 : [Γ ||-<l1> A ≅ B1]) (RA2 : [Γ ||-<l2> A ≅ B2]) :=
    forall t u, [LogRel@{i j k l} l1 | Γ ||- t ≅ u : _ | RA1] <≈> [LogRel@{i' j' k' l'} l2 | Γ ||- t ≅ u : _ | RA2].

  Lemma irrΣ {l1 l2 Γ A B1 B2} (ΣA: [Γ ||-Σ< l1 > A ≅ B1]) (ΣA': [Γ ||-Σ< l2 > A ≅ B2])
    (ihdom: forall Δ (ρ : Δ ≤ Γ) (h : [|- Δ]) B2 (R2 : [Δ ||-< l2 > (ParamRedTy.domL ΣA)⟨ρ⟩ ≅ B2]), irr (PolyRed.shpRed ΣA ρ h) R2)
    (ihcod: forall Δ a b (ρ : Δ ≤ Γ) (h : [|- Δ]) (ha : [PolyRed.shpRed ΣA ρ h | Δ ||- a ≅ b : _]) B2
      (R2 : [Δ ||-< l2 > (ParamRedTy.codL ΣA)[a .: ρ >> tRel] ≅ B2]), irr (PolyRed.posRed ΣA ρ h ha) R2)
    (eqdom: ParamRedTy.domL ΣA' = ParamRedTy.domL ΣA)
    (eqcod: ParamRedTy.codL ΣA' = ParamRedTy.codL ΣA) :
    irr (LRSig' ΣA) (LRSig' ΣA').
  Proof. exact (LogRelIrrelevanceSigId.irrΣ ΣA ΣA' ihdom ihcod eqdom eqcod). Qed.

  Lemma irrId {l1 l2 Γ A B1 B2} (IA: [Γ ||-Id< l1 > A ≅ B1]) (IA': [Γ ||-Id< l2 > A ≅ B2])
    (ih: forall B2 (R2 : [Γ ||-< l2 > IdRedTy.tyL IA ≅ B2]), irr (IdRedTy.tyRed IA) R2)
    (eqty: IdRedTy.tyL IA' = IdRedTy.tyL IA)
    (eqlhs: IdRedTy.lhsL IA' = IdRedTy.lhsL IA)
    (eqrhs: IdRedTy.rhsL IA' = IdRedTy.rhsL IA) :
    irr (LRId' IA) (LRId' IA').
  Proof. exact (LogRelIrrelevanceSigId.irrId IA IA' ih eqty eqlhs eqrhs). Qed.

End IrrelevanceSigId.
