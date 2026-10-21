(** The folding and unfolding lemmas of the logical relation of the
    systems built from LogRel-Coq that have Σ and identity types, with
    respect to levels, generic over the terms: a type reducible at the
    level below that of a universe, through the closure by levels, is
    reducible at that level, and conversely. Each system's
    LogicalRelation/Definition/Def.v re-exports this file and keeps
    redTyRecFwd, a headline theorem, proved by the lemma of the same
    name here.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Def.v at commit 9ca549d, its
    section LogRelRecFoldLemmas. Moved here from the copies of Def.v in
    MLTTSigmaId and MLTTSigmaId_WeakJ, with the terms made a parameter
    and the term formers found by instance resolution
    (LibLogRel.TermFormers).

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel.TermFormers, LibLogRel.JudgmentNotations,
    LibLogRel.NotationsLogRel, LibLogRel.LogRelPrelude,
    LibLogRel.LogRelUniverse, LibLogRel.LogRelDef, LibLogRel.AutoSubst.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import TermFormers JudgmentNotations NotationsLogRel
  LogRelPrelude LogRelUniverse LogRelDef.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.

Section LogRelRecFoldLemmas.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    `{U : HasU term} `{isType : HasIsType term} `{Prod : HasProd term}
    `{Lam : HasLam term} `{App : HasApp term} `{Nat : HasNat term}
    `{Zero : HasZero term} `{Succ : HasSucc term} `{Empty : HasEmpty term}
    `{Sig : HasSig term} `{Pair : HasPair term} `{Fst : HasFst term}
    `{Snd : HasSnd term} `{Id : HasId term} `{Refl : HasRefl term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}.

  Lemma redTyRecFwd@{i j k l} {l Γ U0 U1 A B} (h : URedTy (term := term) (U := U) l Γ U0 U1) :
    [LogRelRec@{j k l} l (URedTy.level h) (URedTy.lt h) | Γ ||- A ≅ B] ->
    [LogRel@{i j k l} (URedTy.level h) | Γ ||- A ≅ B].
  Proof.
    destruct h as [? lt]; cbn.
    pattern level, l , lt.
    (* Employ using to specify the universe level l instead of generating a fresh one *)
    induction lt using TypeLevelLt_rect@{l}.
    cbn. easy.
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Lemma redTyRecBwd@{i j k l} {l Γ U0 U1 A B} (h : URedTy (term := term) (U := U) l Γ U0 U1) :
    [LogRel@{i j k l} (URedTy.level h) | Γ ||- A ≅ B] ->
    [LogRelRec@{j k l} l (URedTy.level h) (URedTy.lt h) | Γ ||- A ≅ B].
  Proof.
    destruct h as [? lt]; cbn.
    (* Employ using to specify the universe level l instead of generating a fresh one *)
    pattern level, l , lt; induction lt using TypeLevelLt_rect@{l}.
    cbn. easy.
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Lemma redTmRecFwd@{i j k l} {l Γ U0 U1 A B t u} (h : URedTy (term := term) (U := U) l Γ U0 U1)
    (RAB : [LogRelRec@{j k l} l (URedTy.level h) (URedTy.lt h) | Γ ||- A ≅ B]) :
    [RAB | _ ||- t ≅ u : _] -> [redTyRecFwd@{i j k l} h RAB | _ ||- t ≅ u : _].
  Proof.
    destruct h as [? []]; now cbn.
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Lemma redTmRecBwd@{i j k l} {l Γ U0 U1 A B t u} (h : URedTy (term := term) (U := U) l Γ U0 U1)
    (RAB : [LogRel@{i j k l} (URedTy.level h) | Γ ||- A ≅ B]) :
    [RAB | _ ||- t ≅ u : _] -> [redTyRecBwd h RAB | _ ||- t ≅ u : _].
  Proof.
    destruct h as [? []]; now cbn.
  Qed.

End LogRelRecFoldLemmas.
