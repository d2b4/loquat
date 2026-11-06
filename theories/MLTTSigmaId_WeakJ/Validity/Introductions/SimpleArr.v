(** Validity of non-dependent function types of D2-W, and of
    application and abstraction at them.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/SimpleArr.v at commit 9ca549d. The
    lemmas are generic over the terms and come from
    LibLogRel.ValidityIntroSimpleArr, which this file re-exports.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: LibLogRel.ValidityIntroSimpleArr.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)


From Loquat.LibLogRel Require Export ValidityIntroSimpleArr.
