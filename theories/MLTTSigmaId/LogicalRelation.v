(** The definition of the logical relation of D2 in one import.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation.v at commit 9ca549d.

    System: MLTTSigmaId. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId.LogicalRelation.Definition.Prelude, .Ne,
    .Universe, .Poly, .Pi, .Sig, .Nat, .Empty, .Id, .Def, .Helper,
    .HelperSigId.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId.LogicalRelation.Definition Require Export Prelude Ne Universe Poly
  Pi Sig Nat Empty Id Def Helper HelperSigId.
