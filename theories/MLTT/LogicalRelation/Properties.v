(** The properties of the logical relation of the MLTT core in one import:
    induction, inversion, escape, irrelevance, symmetry, transitivity,
    weakening, reflection, Kripke instantiation, reduction and normalized
    witnesses.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Properties.v at commit 9ca549d, listing the
    split files.

    System: MLTT. Layer: semantic metatheory.
    Dependencies: MLTT.LogicalRelation, MLTT.LogicalRelation.Induction,
    .Inversion, .Escape, .Irrelevance, .Symmetry, .TransitivityLemmas,
    .Transitivity, .TransitivityConsequences, .Weakening, .Neutral,
    .Reduction, .InstKripke, .NormalRed, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Export CRelationClasses.
From Loquat.MLTT Require Export LogicalRelation.
From Loquat.MLTT.LogicalRelation Require Export Induction Inversion Escape Irrelevance
  Symmetry TransitivityLemmas Transitivity TransitivityConsequences Weakening Neutral
  Reduction InstKripke NormalRed.
