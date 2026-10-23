(** The syntax of D3 in one import: terms, substitution, contexts,
    weakenings, normal forms, untyped reduction and the iterated lifts
    of codes.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Syntax/All.v at commit 9ca549d.

    System: MLTTUniverses. Layer: syntax.
    Dependencies: MLTTUniverses.AutoSubst.Extra, LibLogRel.Utils,
    LibLogRel.Tactics, MLTTUniverses.Notations, LibLogRel.Syntax.Lifts, and
    every file in MLTTUniverses.Syntax.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTUniverses.AutoSubst Require Export Extra.
From Loquat.LibLogRel Require Export Utils Tactics.
From Loquat.MLTTUniverses Require Export Notations.
From Loquat.MLTTUniverses.Syntax Require Export Context NormalForms
  NormalFormsCanonical NormalFormsRen Weakening WeakeningSimpl
  WeakeningLemmas UntypedReduction UntypedReductionLemmas.
From Loquat.LibLogRel.Syntax Require Export Lifts.
