(** Polynomial packs for the logical relation of D2-W: a reducible
    domain under every weakening and a reducible family over it, the
    common part of reducible Π types.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Poly.v at commit 9ca549d. The
    packs are generic over the terms and come from LibLogRel.LogRelPoly,
    which this file re-exports; this system's renaming, substitution,
    variables and weak-head normal types are found for them by instance
    resolution and unification.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: LibLogRel.LogRelPoly.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Export LogRelPoly.
