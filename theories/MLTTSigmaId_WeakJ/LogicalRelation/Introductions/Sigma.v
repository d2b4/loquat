(** Reducibility of Σ types: their domain and codomain are reducible,
    reducible pairs are built from their projections, and the
    projections of reducible terms are reducible.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Introductions/Sigma.v at commit 9ca549d, up
    to sndRed; the rest of that file is in
    MLTTSigmaId_WeakJ.LogicalRelation.Introductions.SigmaPair. The lemmas are
    generic over the terms and come from LibLogRel.LogRelIntroSigma,
    which this file re-exports; sndRed, a headline theorem, is restated
    here and proved by the library's.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId_WeakJ.Syntax.All, MLTTSigmaId_WeakJ.GenericAll,
    LibLogRel.NotationsLogRel, MLTTSigmaId_WeakJ.LogicalRelation,
    MLTTSigmaId_WeakJ.LogicalRelation.Properties, LibLogRel.LogRelIntroSigma.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Properties.
From Loquat.LibLogRel Require Export LogRelIntroSigma.

Set Universe Polymorphism.

(** The lemmas are generic over the terms and come from
    LibLogRel.LogRelIntroSigma, which this file re-exports; sndRed, a
    headline theorem, is stated here for this system's logical
    relation. *)

Theorem sndRed `{GenericTypingProperties} {l Δ F F' G G'} {p p'}
  (RΣ : [Δ ||-<l> tSig F G ≅ tSig F' G'])
  (RΣn := LRSig' (normRedΣ RΣ))
  (Rp : [Δ ||-<l> p ≅ p' : _ | RΣn])
  (RGfstp : [Δ ||-<l> G[(tFst p)..] ≅ G'[(tFst p')..]]) :
  [Δ ||-<l> tSnd p ≅ tSnd p' : _ | RGfstp].
Proof. exact (LogRelIntroSigma.sndRed RΣ Rp RGfstp). Qed.
