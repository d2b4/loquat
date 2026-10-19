(** The logical relation of D2-W, an inductive relation bundling
    the reducibility of each type former, and its closure by levels.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Def.v at commit 9ca549d.
    The relation and its closure by levels are generic over the terms
    and come from LibLogRel.LogRelDef, which this file re-exports; the
    term formers they take are given here for this system's terms, as
    instances of LibLogRel.TermFormers. The folding lemmas stay here.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId_WeakJ.Syntax.All, MLTTSigmaId_WeakJ.GenericAll,
    LibLogRel.NotationsLogRel, MLTTSigmaId_WeakJ.LogicalRelation.Definition.Prelude,
    .Universe,
    LibLogRel.TermFormers, LibLogRel.LogRelDef.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Definition Require Import Prelude Universe.
From Loquat.LibLogRel Require Import TermFormers.
From Loquat.LibLogRel Require Export LogRelDef.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.

(** ** The term formers of the logical relation *)

(** Each hint gives the former itself, so that the generic relation,
    once elaborated, mentions this system's constructors. *)

#[export] Hint Extern 0 (HasU _) => exact U : typeclass_instances.
#[export] Hint Extern 0 (HasIsType _) => exact isType : typeclass_instances.
#[export] Hint Extern 0 (HasProd _) => exact tProd : typeclass_instances.
#[export] Hint Extern 0 (HasLam _) => exact tLambda : typeclass_instances.
#[export] Hint Extern 0 (HasApp _) => exact tApp : typeclass_instances.
#[export] Hint Extern 0 (HasNat _) => exact tNat : typeclass_instances.
#[export] Hint Extern 0 (HasZero _) => exact tZero : typeclass_instances.
#[export] Hint Extern 0 (HasSucc _) => exact tSucc : typeclass_instances.
#[export] Hint Extern 0 (HasEmpty _) => exact tEmpty : typeclass_instances.
#[export] Hint Extern 0 (HasSig _) => exact tSig : typeclass_instances.
#[export] Hint Extern 0 (HasPair _) => exact tPair : typeclass_instances.
#[export] Hint Extern 0 (HasFst _) => exact tFst : typeclass_instances.
#[export] Hint Extern 0 (HasSnd _) => exact tSnd : typeclass_instances.
#[export] Hint Extern 0 (HasId _) => exact tId : typeclass_instances.
#[export] Hint Extern 0 (HasRefl _) => exact tRefl : typeclass_instances.

(** ** Folding and unfolding lemmas of the logical relation wrt levels *)

Section LogRelRecFoldLemmas.
  Context `{ta : tag}
    `{!WfContext ta} `{!WfType ta} `{!Typing ta}
    `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
    `{!RedType ta} `{!RedTerm ta}.

  Lemma redTyRecFwd@{i j k l} {l Γ U0 U1 A B} (h : [Γ ||-U<l> U0 ≅ U1]) :
    [LogRelRec@{j k l} l (URedTy.level h) (URedTy.lt h) | Γ ||- A ≅ B] ->
    [LogRel@{i j k l} (URedTy.level h) | Γ ||- A ≅ B].
  Proof.
    destruct h as [? lt]; cbn.
    pattern level, l , lt.
    (* Employ using to specify the universe level l instead of generating a fresh one *)
    induction lt using TypeLevelLt_rect@{l}.
    cbn. easy.
  Defined.

  Lemma redTyRecBwd@{i j k l} {l Γ U0 U1 A B} (h : [Γ ||-U<l> U0 ≅ U1]) :
    [LogRel@{i j k l} (URedTy.level h) | Γ ||- A ≅ B] ->
    [LogRelRec@{j k l} l (URedTy.level h) (URedTy.lt h) | Γ ||- A ≅ B].
  Proof.
    destruct h as [? lt]; cbn.
    (* Employ using to specify the universe level l instead of generating a fresh one *)
    pattern level, l , lt; induction lt using TypeLevelLt_rect@{l}.
    cbn. easy.
  Defined.

  Lemma redTmRecFwd@{i j k l} {l Γ U0 U1 A B t u} (h : [Γ ||-U<l> U0 ≅ U1])
    (RAB : [LogRelRec@{j k l} l (URedTy.level h) (URedTy.lt h) | Γ ||- A ≅ B]) :
    [RAB | _ ||- t ≅ u : _] -> [redTyRecFwd@{i j k l} h RAB | _ ||- t ≅ u : _].
  Proof.
    destruct h as [? []]; now cbn.
  Defined.

  Lemma redTmRecBwd@{i j k l} {l Γ U0 U1 A B t u} (h : [Γ ||-U<l> U0 ≅ U1])
    (RAB : [LogRel@{i j k l} (URedTy.level h) | Γ ||- A ≅ B]) :
    [RAB | _ ||- t ≅ u : _] -> [redTyRecBwd h RAB | _ ||- t ≅ u : _].
  Proof.
    destruct h as [? []]; now cbn.
  Qed.

End LogRelRecFoldLemmas.
