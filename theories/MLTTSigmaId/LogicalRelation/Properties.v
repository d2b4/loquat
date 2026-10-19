(** The properties of the logical relation of D2 in one import:
    induction, inversion, escape, irrelevance, symmetry, transitivity,
    weakening, reflection, Kripke instantiation, reduction and normalized
    witnesses.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Properties.v at commit 9ca549d, listing the
    split files.

    System: MLTTSigmaId. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId.LogicalRelation,
    MLTTSigmaId.LogicalRelation.Induction, .Inversion, .Escape,
    .IrrelevanceSigId, .Irrelevance, .SymmetryLemmas, .Symmetry,
    .TransitivityLemmas, .TransitivityLemmasSigId, .Transitivity,
    .TransitivityConsequences, .WeakeningLemmas, .Weakening,
    .NeutralLemmas, .Neutral, .ReductionLemmas, .Reduction, .InstKripke,
    .NormalRed, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Export CRelationClasses.
From Loquat.MLTTSigmaId Require Export LogicalRelation.
From Loquat.MLTTSigmaId.LogicalRelation Require Export Induction Inversion Escape
  IrrelevanceSigId Irrelevance SymmetryLemmas Symmetry TransitivityLemmas
  TransitivityLemmasSigId Transitivity TransitivityConsequences WeakeningLemmas Weakening
  NeutralLemmas Neutral ReductionLemmas Reduction InstKripke NormalRed.
