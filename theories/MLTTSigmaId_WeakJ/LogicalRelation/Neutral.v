(** Reflection for the logical relation of D2-W: well-typed neutral
    terms related by neutral conversion are reducibly equal at every
    reducible type, and in particular so is the last variable; first
    one type former at a time, at the universe, at neutral types, and
    at Π and Σ types.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Neutral.v at commit 9ca549d. The lemmas are
    generic over the terms and come from LibLogRel.LogRelNeutralLemmas
    and LibLogRel.LogRelNeutral, which this file re-exports;
    reflect_Sig, reflect_Id and reflectLR, headline theorems, are
    restated here and proved by the library's.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import TransitivityConsequences.
From Loquat.LibLogRel Require Export LogRelNeutralLemmas LogRelNeutral.

Set Universe Polymorphism.

Theorem reflect_Sig `{GenericTypingProperties} {l Γ A B}
  (RA : [Γ ||-Σ< l > A ≅ B])
  (ihdom : forall (Δ : context) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ]),
        reflect (PolyRed.shpRed RA ρ h))
  (ihcod : forall (Δ : context) (a b : term) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ])
          (ha : [PolyRed.shpRed RA ρ h | Δ ||- a ≅ b: _]),
        reflect (PolyRed.posRed RA ρ h ha))
  : reflect (LRSig' RA).
Proof. exact (LogRelNeutralLemmas.reflect_Sig RA ihdom ihcod). Qed.

Theorem reflect_Id `{GenericTypingProperties} {l Γ A B}
  (IA : [Γ ||-Id<l> A ≅ B]) : reflect (LRId' IA).
Proof. exact (LogRelNeutral.reflect_Id IA). Qed.

Theorem reflectLR `{GenericTypingProperties} {l Γ A B}
  (RA : [Γ ||-<l> A ≅ B]) : reflect RA.
Proof. exact (LogRelNeutral.reflectLR RA). Qed.
