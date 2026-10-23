(** The syntax of D2-W in one import: terms, substitution, contexts,
    weakenings, normal forms and untyped reduction.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Syntax/All.v at commit 9ca549d.

    System: MLTTSigmaId_WeakJ. Layer: syntax.
    Dependencies: MLTTSigmaId_WeakJ.AutoSubst.Extra, LibLogRel.Utils,
    LibLogRel.Tactics, MLTTSigmaId_WeakJ.Notations,
    LibLogRel.Syntax.BasicAst, and every file in MLTTSigmaId_WeakJ.Syntax.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId_WeakJ.AutoSubst Require Export Extra.
From Loquat.LibLogRel Require Export Utils Tactics.
From Loquat.MLTTSigmaId_WeakJ Require Export Notations.
From Loquat.LibLogRel.Syntax Require Export BasicAst.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Export Context NormalForms
  NormalFormsCanonical NormalFormsRen Weakening WeakeningSimpl
  WeakeningLemmas UntypedReduction UntypedReductionLemmas.
