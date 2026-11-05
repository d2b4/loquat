(** Validity for D2-W: valid contexts, and the types, terms and
    reductions that are reducible under every pair of related
    substitutions, so that validity is the logical relation closed
    under substitution.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Validity.v at commit 9ca549d, up to its section
    Inductions, which is in MLTTSigmaId_WeakJ.Validity.Induction. The
    definitions are generic over the terms and come from
    LibLogRel.ValidityDef, which this file re-exports.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: LibLogRel.ValidityDef.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Export ValidityDef.
