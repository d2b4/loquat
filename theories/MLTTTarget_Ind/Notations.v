(** Notations for the judgments of D5-Ind, as D5's are, at D5-Ind's
    terms: the classes of LibLogRel.JudgmentNotations, each named for
    these terms, and the inductive [class]; D5-Ind's type of contexts,
    with the relation of LibLogRel.Syntax.ContextAccess that gives a de
    Bruijn index its type; and the class of the global signature, the
    declarations of the families that the judgments read, which they
    take from their context.

    Source: Adapted from D5's files MLTTTarget/Notations.v and
    MLTTTarget/Syntax/Context.v, themselves adapted from LogRel-Coq
    (Adjedj, Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à
    la Coq, CPP 2024) at commit 9ca549d, as their headers and ledger
    rows record; the signature is written here, after the global
    signature of variant (A) of the experiment "Inductive families on
    a small system" (docs/experiments/inductive-families.md, its
    Typing.v).

    System: MLTTTarget_Ind. Layer: specification.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Export JudgmentNotations.
From Loquat.LibLogRel.Syntax Require Export ContextAccess.
From Loquat.MLTTTarget_Ind.AutoSubst Require Import Ast.
From Loquat.MLTTTarget.Families Require Import Schema.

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

(** ** Contexts *)

(** A context is a list of types, the first the type of the index 0. *)
Notation context := (list term).

(** ** The global signature *)

(** The declarations of the families, the [d]-th declaring the family
    [tInd d], each checked over those before it by Families/Schema.v.
    A class, so that the judgments, and the notations naming them, take
    it from the context. *)
Class Signature := signature : fsig term.
