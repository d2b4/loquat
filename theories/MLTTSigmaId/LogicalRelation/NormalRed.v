(** Normalized witnesses of reducibility for D2: a reducible
    type already in weak-head normal form has a witness whose reducts
    are the type itself.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/NormalRed.v at commit 9ca549d. The
    definitions are generic over the terms and come from
    LibLogRel.LogRelNormalRed, which this file re-exports; normRedΣ and
    normRedId, headline theorems, are restated here and defined by the
    library's.

    System: MLTTSigmaId. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId.Syntax.All, MLTTSigmaId.GenericAll,
    LibLogRel.NotationsLogRel, MLTTSigmaId.LogicalRelation,
    MLTTSigmaId.LogicalRelation.Inversion,
    LibLogRel.LogRelNormalRed, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTSigmaId.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId Require Import GenericAll LogicalRelation.
From Loquat.MLTTSigmaId.LogicalRelation Require Import Inversion.
From Loquat.LibLogRel Require Export LogRelNormalRed.

Set Universe Polymorphism.

(** The definitions are generic over the terms and come from
    LibLogRel.LogRelNormalRed, which this file re-exports; normRedΣ and
    normRedId, headline theorems, are stated here for this system's
    logical relation. *)

Definition normRedΣ `{GenericTypingProperties} {Γ F F' G G' l}
  (h : [Γ ||-<l> tSig F G ≅ tSig F' G']) : [Γ ||-Σ<l> tSig F G ≅ tSig F' G'] :=
  LogRelNormalRed.normRedΣ h.

Definition normRedId `{GenericTypingProperties} {Γ A A' x x' y y' l}
  (h : [Γ ||-<l> tId A x y ≅ tId A' x' y']) : [Γ ||-Id<l> tId A x y ≅ tId A' x' y'] :=
  LogRelNormalRed.normRedId h.
