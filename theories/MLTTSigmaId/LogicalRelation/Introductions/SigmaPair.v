(** Reducibility of pairs: their projections compute to their
    components, η holds for reducible terms of Σ types, and pairs of
    reducible components are reducible.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Introductions/Sigma.v at commit 9ca549d, from
    pairFstRed to the end; the lemmas before it are in
    MLTTSigmaId.LogicalRelation.Introductions.Sigma. The lemmas are
    generic over the terms and come from LibLogRel.LogRelIntroSigmaPair,
    which this file re-exports; sigEtaRed and pairCongRed, headline
    theorems, are restated here and proved by the library's.

    System: MLTTSigmaId. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId.Syntax.All, MLTTSigmaId.GenericAll,
    LibLogRel.NotationsLogRel, MLTTSigmaId.LogicalRelation,
    MLTTSigmaId.LogicalRelation.Properties,
    LibLogRel.LogRelIntroSigmaPair.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId Require Import GenericAll LogicalRelation.
From Loquat.MLTTSigmaId.LogicalRelation Require Import Properties.
From Loquat.LibLogRel Require Export LogRelIntroSigmaPair.

Set Universe Polymorphism.

(** The lemmas are generic over the terms and come from
    LibLogRel.LogRelIntroSigmaPair, which this file re-exports;
    sigEtaRed and pairCongRed, headline theorems, are stated here for
    this system's logical relation. *)

Theorem sigEtaRed `{GenericTypingProperties} {Γ A A' B B' l p p'}
  (RΣ0 : [Γ ||-<l> tSig A B ≅ tSig A' B'])
  (RΣn := normRedΣ RΣ0)
  (RΣ := LRSig' RΣn)
  (RA : [Γ ||-<l> A ≅ A'])
  (RBfst : [Γ ||-<l> B[(tFst p)..] ≅ B'[(tFst p')..]])
  (Rp : [Γ ||-<l> p : _ | RΣ])
  (Rp' : [Γ ||-<l> p' : _ | RΣ])
  (Rfstpp' : [Γ ||-<l> tFst p ≅ tFst p' : _ | RA])
  (Rsndpp' : [Γ ||-<l> tSnd p ≅ tSnd p' : _ | RBfst]) :
  [Γ ||-<l> p ≅ p' : _ | RΣ].
Proof.
  exact (LogRelIntroSigmaPair.sigEtaRed RΣ0 RA RBfst Rp Rp' Rfstpp' Rsndpp').
Qed.

Theorem pairCongRed `{GenericTypingProperties} {Γ A A' B B' a a' b b' l}
  (RΣ0 : [Γ ||-<l> tSig A B ≅ tSig A' B'])
  (RΣ := normRedΣ RΣ0)
  (RΣ' := LRSig' RΣ)
  (RA : [Γ ||-<l> A ≅ A'])
  (RBa : [Γ ||-<l> B[a..] ≅ B'[a'..] ])
  (Ra : [Γ ||-<l> a ≅ a' : A | RA])
  (Rb : [Γ ||-<l> b ≅ b' : _ | RBa ]) :
  [Γ ||-<l> tPair A B a b ≅ tPair A' B' a' b' : _ | RΣ'].
Proof. exact (LogRelIntroSigmaPair.pairCongRed RΣ0 RA RBa Ra Rb). Qed.
