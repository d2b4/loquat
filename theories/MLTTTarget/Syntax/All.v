(** The syntax of D5 in one import: terms, substitution, contexts,
    weakenings, normal forms, untyped reduction and the iterated lifts
    of codes.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Syntax/All.v at commit 9ca549d.

    System: MLTTTarget. Layer: syntax.
    Dependencies: MLTTTarget.AutoSubst.Extra, LibLogRel.Utils,
    LibLogRel.Tactics, MLTTTarget.Notations, LibLogRel.Syntax.Lifts, and
    every file in MLTTTarget.Syntax.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTTarget.AutoSubst Require Export Extra.
From Loquat.LibLogRel Require Export Utils Tactics.
From Loquat.MLTTTarget Require Export Notations.
From Loquat.MLTTTarget.Syntax Require Export Context NormalForms
  NormalFormsCanonical NormalFormsRen Weakening WeakeningSimpl
  WeakeningLemmas UntypedReduction UntypedReductionLemmas.
From Loquat.LibLogRel.Syntax Require Export Lifts.
