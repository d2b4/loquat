(** The syntax of D5-Ind in one import: terms with the families' forms,
    substitution, contexts and the global signature, weakenings, normal
    forms, untyped reduction and the iterated lifts of codes.

    Source: Adapted from D5's file MLTTTarget/Syntax/All.v, itself
    adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard, Pédrot
    and Pujet, Martin-Löf à la Coq, CPP 2024), file theories/Syntax/All.v
    at commit 9ca549d, as D5's file's header and ledger row record.
    D5-Ind's contexts are in its Notations.v, and its renamings of
    normal forms and weakenings' simplifications in NormalFormsCanonical.v
    and WeakeningLemmas.v.

    System: MLTTTarget_Ind. Layer: syntax.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTTarget_Ind.AutoSubst Require Export Extra.
From Loquat.LibLogRel Require Export Utils Tactics.
From Loquat.MLTTTarget_Ind Require Export Notations.
From Loquat.MLTTTarget_Ind.Syntax Require Export NormalForms
  NormalFormsCanonical Weakening WeakeningLemmas UntypedReduction UntypedReductionLemmas.
From Loquat.LibLogRel.Syntax Require Export Lifts.
