(** Reducibility of a type former with one parameter and one family,
    such as Π, from a reducible polynomial of its domain and codomain.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Introductions/Poly.v at commit 9ca549d. The
    lemmas are generic over the terms and come from
    LibLogRel.LogRelIntroPoly, which this file re-exports.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: LibLogRel.LogRelIntroPoly.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Export LogRelIntroPoly.
