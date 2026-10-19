(** Notations for the judgments of D2-W, typing, conversion, neutral
    conversion and reduction, as classes indexed by a tag, so that
    declarative and algorithmic judgments share them. The classes,
    generic over the terms, and their notations are in
    LibLogRel.JudgmentNotations since 2026-10-19; here each class is
    named for these terms, as is the inductive [class].

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Notations.v at commit 9ca549d. The notations for the
    logical relation and validity are left out until those are adapted.

    System: MLTTSigmaId_WeakJ. Layer: specification.
    Dependencies: LibLogRel.JudgmentNotations, MLTTSigmaId_WeakJ.AutoSubst.Ast.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Export JudgmentNotations.
From Loquat.MLTTSigmaId_WeakJ.AutoSubst Require Import Ast.

(** The classes of a judgment, named for these terms. *)
Notation class := (Loquat.LibLogRel.JudgmentNotations.class term).

(** The classes of judgments, named for these terms. *)
Notation WfContext := (Loquat.LibLogRel.JudgmentNotations.WfContext term).
Notation WfType := (Loquat.LibLogRel.JudgmentNotations.WfType term).
Notation Typing := (Loquat.LibLogRel.JudgmentNotations.Typing term).
Notation Inferring := (Loquat.LibLogRel.JudgmentNotations.Inferring term).
Notation InferringRed := (Loquat.LibLogRel.JudgmentNotations.InferringRed term).
Notation Checking := (Loquat.LibLogRel.JudgmentNotations.Checking term).
Notation ConvType := (Loquat.LibLogRel.JudgmentNotations.ConvType term).
Notation ConvTypeRed := (Loquat.LibLogRel.JudgmentNotations.ConvTypeRed term).
Notation ConvTerm := (Loquat.LibLogRel.JudgmentNotations.ConvTerm term).
Notation ConvTermRed := (Loquat.LibLogRel.JudgmentNotations.ConvTermRed term).
Notation ConvNeu := (Loquat.LibLogRel.JudgmentNotations.ConvNeu term).
Notation ConvNeuRed := (Loquat.LibLogRel.JudgmentNotations.ConvNeuRed term).
Notation ConvNeuConv := (Loquat.LibLogRel.JudgmentNotations.ConvNeuConv term).
Notation RedType := (Loquat.LibLogRel.JudgmentNotations.RedType term).
Notation OneStepRedTerm := (Loquat.LibLogRel.JudgmentNotations.OneStepRedTerm term).
Notation RedTerm := (Loquat.LibLogRel.JudgmentNotations.RedTerm term).
