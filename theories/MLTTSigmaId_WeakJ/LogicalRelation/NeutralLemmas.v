(** Reflection for the logical relation of D2-W, one type former at a
    time: well-typed neutral terms related by neutral conversion are
    reducibly equal at the universe, at neutral types, and at Π and Σ
    types.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Neutral.v at commit 9ca549d, to the end of
    section ReflectSig; the rest of that file is in
    MLTTSigmaId_WeakJ.LogicalRelation.Neutral. The lemmas are generic over the
    terms and come from LibLogRel.LogRelNeutralLemmas, which this file
    re-exports; reflect_Sig, a headline theorem, is restated here and
    proved by the library's.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId_WeakJ.Syntax.All, MLTTSigmaId_WeakJ.GenericAll,
    LibLogRel.NotationsLogRel, MLTTSigmaId_WeakJ.LogicalRelation,
    MLTTSigmaId_WeakJ.LogicalRelation.TransitivityConsequences,
    LibLogRel.LogRelNeutralLemmas, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import TransitivityConsequences.
From Loquat.LibLogRel Require Export LogRelNeutralLemmas.

Set Universe Polymorphism.

(** The lemmas are generic over the terms and come from
    LibLogRel.LogRelNeutralLemmas, which this file re-exports;
    reflect_Sig, a headline theorem, is stated here for this system's
    logical relation. *)

Theorem reflect_Sig `{GenericTypingProperties} {l Γ A B}
  (RA : [Γ ||-Σ< l > A ≅ B])
  (ihdom : forall (Δ : context) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ]),
        reflect (PolyRed.shpRed RA ρ h))
  (ihcod : forall (Δ : context) (a b : term) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ])
          (ha : [PolyRed.shpRed RA ρ h | Δ ||- a ≅ b: _]),
        reflect (PolyRed.posRed RA ρ h ha))
  : reflect (LRSig' RA).
Proof. exact (LogRelNeutralLemmas.reflect_Sig RA ihdom ihcod). Qed.
