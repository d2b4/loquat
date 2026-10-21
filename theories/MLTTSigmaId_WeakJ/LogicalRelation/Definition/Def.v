(** The logical relation of D2-W, an inductive relation bundling
    the reducibility of each type former, and its closure by levels.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Def.v at commit 9ca549d.
    The relation and its closure by levels are generic over the terms
    and come from LibLogRel.LogRelDef, which this file re-exports; the
    term formers they take are the instances of LibLogRel.TermFormers
    given in GenericTyping.v. The folding lemmas are generic over the
    terms too and come from LibLogRel.LogRelFold, also re-exported;
    redTyRecFwd, a headline theorem, is restated here and proved by the
    library's.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId_WeakJ.Syntax.All, MLTTSigmaId_WeakJ.GenericAll,
    LibLogRel.NotationsLogRel, MLTTSigmaId_WeakJ.LogicalRelation.Definition.Prelude,
    .Universe,
    LibLogRel.LogRelDef, LibLogRel.LogRelFold.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Definition Require Import Prelude Universe.
From Loquat.LibLogRel Require Export LogRelDef LogRelFold.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.

(** ** Folding and unfolding lemmas of the logical relation wrt levels *)

(** The lemmas come from LibLogRel.LogRelFold; redTyRecFwd, a headline
    theorem, is stated here for this system's logical relation. *)

Section LogRelRecFoldLemmas.
  Context `{ta : tag}
    `{!WfContext ta} `{!WfType ta} `{!Typing ta}
    `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
    `{!RedType ta} `{!RedTerm ta}.

  Lemma redTyRecFwd@{i j k l} {l Γ U0 U1 A B} (h : [Γ ||-U<l> U0 ≅ U1]) :
    [LogRelRec@{j k l} l (URedTy.level h) (URedTy.lt h) | Γ ||- A ≅ B] ->
    [LogRel@{i j k l} (URedTy.level h) | Γ ||- A ≅ B].
  Proof. exact (LogRelFold.redTyRecFwd h). Defined. (* data: a witness in Type; matches and projections on it reduce *)

End LogRelRecFoldLemmas.
