(** Weak-head normalising terms of D5: terms that reduce to a
    weak-head normal form.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/NormalisationDefinition.v at commit
    9ca549d, the record normalising, which is generic over the terms
    and comes from LibLogRel.NormalisationDefinition. D5's deep
    normalisation, which D3 states in DeepNormDefinition.v, is not yet
    written.

    The file is D3's MLTTUniverses.TypingProperties.NormalisationDefinition,
    unchanged but for its imports, which give D5's terms.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: LibLogRel.Utils, LibLogRel.NormalisationDefinition,
    MLTTTarget.Syntax.All.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.LibLogRel Require Export NormalisationDefinition.

(** The record is generic over the terms and comes from
    LibLogRel.NormalisationDefinition, which this file re-exports; it
    is named here for this system's reduction and normal forms. *)

Notation normalising := (Loquat.LibLogRel.NormalisationDefinition.normalising
  (term := term) (red := RedClosureAlg) (whnf := whnf)).

(** A normal form normalises to itself. *)

Example normalising_zero : normalising tZero.
Proof.
  exists tZero.
  - reflexivity.
  - constructor.
Qed.
