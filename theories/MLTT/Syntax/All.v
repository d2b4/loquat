(** The syntax of the MLTT core in one import: terms, substitution,
    contexts, weakenings, normal forms and untyped reduction.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Syntax/All.v at commit 9ca549d.

    System: MLTT. Layer: syntax.
    Dependencies: MLTT.AutoSubst.Extra, LibLogRel.Utils, LibLogRel.Tactics,
    MLTT.Notations, LibLogRel.Syntax.BasicAst, and every file in
    MLTT.Syntax.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTT.AutoSubst Require Export Extra.
From Loquat.LibLogRel Require Export Utils Tactics.
From Loquat.MLTT Require Export Notations.
From Loquat.LibLogRel.Syntax Require Export BasicAst.
From Loquat.MLTT.Syntax Require Export Context NormalForms NormalFormsRen
  Weakening WeakeningSimpl WeakeningLemmas UntypedReduction
  UntypedReductionLemmas.
