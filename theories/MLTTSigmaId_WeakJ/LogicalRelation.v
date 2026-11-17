(** The definition of the logical relation of D2-W in one import.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation.v at commit 9ca549d.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Export LogRelPoly.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Definition Require Export Nat Id
  Def Helper HelperSigId.
