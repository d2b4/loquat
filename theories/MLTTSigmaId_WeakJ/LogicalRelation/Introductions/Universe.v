(** Reducibility of the universe of D2-W, and of the types
    that are reducible as terms of the universe.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Introductions/Universe.v at commit 9ca549d. The
    lemmas are generic over the terms and come from
    LibLogRel.LogRelIntroUniverse, which this file re-exports.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: LibLogRel.LogRelIntroUniverse.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Export LogRelIntroUniverse.
