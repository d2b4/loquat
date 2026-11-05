(** Induction and inversion principles for valid contexts of D2-W,
    and tactics that instantiate validity hypotheses at a valid
    substitution.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Validity.v at commit 9ca549d, from its section
    Inductions to the end. The principles and tactics are generic over
    the terms and come from LibLogRel.ValidityInduction, which this
    file re-exports.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: LibLogRel.ValidityInduction.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Export ValidityInduction.
