(** Validity of a type former with one parameter and one family, such
    as Π, from valid domain and codomain.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Poly.v at commit 9ca549d, without
    the unused equation eq_subst_1. The lemmas are generic over the
    terms and come from LibLogRel.ValidityIntroPoly, which this file
    re-exports.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: LibLogRel.ValidityIntroPoly.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)


From Loquat.LibLogRel Require Export ValidityIntroPoly.
