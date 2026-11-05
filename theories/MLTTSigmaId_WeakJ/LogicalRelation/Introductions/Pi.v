(** Reducibility of Π types of D2-W from a reducible
    domain and codomain.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Introductions/Pi.v at commit 9ca549d. The
    lemmas are generic over the terms and come from
    LibLogRel.LogRelIntroPi, which this file re-exports.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: LibLogRel.LogRelIntroPi.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Export LogRelIntroPi.
