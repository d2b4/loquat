(** The definition of the logical relation of the MLTT core in one import.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation.v at commit 9ca549d.

    System: MLTT. Layer: semantic metatheory.
    Dependencies: MLTT.LogicalRelation.Definition.Prelude, .Ne,
    .Universe, .Poly, .Pi, .Nat, .Empty, .Def, .Helper.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTT.LogicalRelation.Definition Require Export Prelude Ne Universe Poly Pi Nat Empty Def Helper.
