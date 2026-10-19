(** Weak-head normalising terms of D2: terms that reduce to a
    weak-head normal form.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/NormalisationDefinition.v at commit
    9ca549d, the record normalising; deep normalisation is in
    DeepNormDefinition.v.

    System: MLTTSigmaId. Layer: semantic metatheory.
    Dependencies: LibLogRel.Utils, MLTTSigmaId.Syntax.All.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTSigmaId.Syntax Require Import All.

Record normalising (t : term) := {
  norm_val : term;
  norm_red : [ t ⤳* norm_val ];
  norm_whnf : whnf norm_val;
}.

(** A normal form normalises to itself. *)

Example normalising_zero : normalising tZero.
Proof.
  exists tZero.
  - reflexivity.
  - constructor.
Qed.
