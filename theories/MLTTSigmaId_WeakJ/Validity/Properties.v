(** Valid substitutions in D2-W: extension by a reducible term,
    weakening and lifting under a binder; and weakening and embedding of
    valid types and terms by one variable or one level.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Properties.v at commit 9ca549d, up to
    embValidTyOne; the rest is in MLTTSigmaId_WeakJ.Validity.Escape. The
    lemmas are generic over the terms and come from
    LibLogRel.ValidityProperties, which this file re-exports.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: LibLogRel.ValidityProperties.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Export ValidityProperties.
