(** Reducibility of Σ types: their domain and codomain are reducible,
    reducible pairs are built from their projections, and the
    projections of reducible terms are reducible.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Introductions/Sigma.v at commit 9ca549d, up
    to sndRed; the rest of that file is in
    MLTTSigmaId.LogicalRelation.Introductions.SigmaPair. The lemmas are
    generic over the terms and come from LibLogRel.LogRelIntroSigma,
    which this file re-exports; sndRed, a headline theorem, is restated
    here and proved by the library's.

    System: MLTTSigmaId. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId.Syntax.All, MLTTSigmaId.GenericAll,
    LibLogRel.NotationsLogRel, MLTTSigmaId.LogicalRelation,
    MLTTSigmaId.LogicalRelation.Properties, LibLogRel.LogRelIntroSigma.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId Require Import GenericAll LogicalRelation.
From Loquat.MLTTSigmaId.LogicalRelation Require Import Properties.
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
