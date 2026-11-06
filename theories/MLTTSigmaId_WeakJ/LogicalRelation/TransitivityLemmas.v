(** The cases of transitivity of the logical relation of D2-W
    for neutral and Π types, and the statement they prove.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Transitivity.v at commit 9ca549d, its
    section TransitivityLemmas; its sections transΣ and transId are in
    MLTTSigmaId_WeakJ.LogicalRelation.TransitivityLemmasSigId. The lemmas are
    generic over the terms and come from
    LibLogRel.LogRelTransitivityLemmas, which this file re-exports.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: LibLogRel.LogRelTransitivityLemmas.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Export LogRelTransitivityLemmas.
