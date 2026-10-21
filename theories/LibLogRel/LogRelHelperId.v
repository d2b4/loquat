(** Rebundled form of the reducibility of identity types, for the
    logical relation of LibLogRel.LogRelDef, that hides the separation
    of data and adequacy, generic over the terms. Each system's
    LogicalRelation/Definition/HelperSigId.v re-exports it and gives
    the access to weak-head normal forms, whose proofs use its
    normal-form constructors.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Helper.v at commit 9ca549d:
    the record IdRedTy with its conversions to and from the packs,
    IdRedTmEq, IdPropEq and LRId'. Moved here from the copies of
    MLTTSigmaId's and MLTTSigmaId_WeakJ's
    LogicalRelation/Definition/HelperSigId.v, with the terms made a
    parameter, the term formers found by instance resolution
    (LibLogRel.TermFormers), and substitution and variables reached by
    instance resolution.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel.Tactics, LibLogRel.TermFormers,
    LibLogRel.JudgmentNotations, LibLogRel.GenericJudgments,
    LibLogRel.NotationsLogRel, LibLogRel.LogRelPrelude,
    LibLogRel.LogRelUniverse, LibLogRel.LogRelId, LibLogRel.LogRelDef,
    LibLogRel.AutoSubst, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.LibLogRel Require Import Tactics TermFormers JudgmentNotations GenericJudgments
  NotationsLogRel LogRelPrelude LogRelUniverse LogRelId LogRelDef.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.

Module IdRedTy.
Section IdRedTy.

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

  Record IdRedTy@{i j k l} {Γ : list term} {l} {A B : term}
  : Type :=
  {
    tyL : term ;
    tyR : term ;
    lhsL : term ;
    lhsR : term ;
    rhsL : term ;
    rhsR : term ;
    redL : [Γ |- A :⤳*: Id tyL lhsL rhsL] ;
    redR : [Γ |- B :⤳*: Id tyR lhsR rhsR] ;
    eq : [Γ |- Id tyL lhsL rhsL ≅ Id tyR lhsR rhsR] ;
    tyRed : [ LogRel@{i j k l} l | Γ ||- tyL ≅ tyR ] ;
    lhsRed : [ tyRed | Γ ||- lhsL ≅ lhsR : _ ] ;
    rhsRed : [ tyRed | Γ ||- rhsL ≅ rhsR : _ ] ;
    (* Bake in PER property for reducible conversion at ty  to cut dependency cycles *)
    tyPER : PER tyRed.(LRPack.eqTm) ;
  }.



  Definition from@{i j k l} {Γ l A B}
    {IA : (LogRelId.IdRedTyPack.IdRedTyPack@{k} (term := term) (Id := Id)) Γ A B}
    (IAad : (LogRelId.IdRedTyPack.IdRedTyAdequate@{k l} (term := term) (Id := Id)) (LogRel@{i j k l} l) IA)
    : @IdRedTy@{i j k l} Γ l A B.
  Proof.
    unshelve econstructor; try (exact IA.(IdRedTyPack.redL) + exact IA.(IdRedTyPack.redR)).
    - econstructor; apply IAad.
    - exact IA.(IdRedTyPack.eq).
    - exact IA.(IdRedTyPack.lhsRed).
    - exact IA.(IdRedTyPack.rhsRed).
    - exact IA.(IdRedTyPack.tyPER).
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Definition toPack@{i j k l} {Γ l A B} (IA : @IdRedTy@{i j k l} Γ l A B)
    : (LogRelId.IdRedTyPack.IdRedTyPack@{k} (term := term) (Id := Id)) Γ A B.
  Proof.
    unshelve econstructor; try (exact IA.(IdRedTy.redL) + exact IA.(IdRedTy.redR)).
    - apply IA.(tyRed).
    - exact IA.(eq).
    - exact IA.(lhsRed).
    - exact IA.(rhsRed).
    - exact IA.(IdRedTy.tyPER).
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Definition to@{i j k l} {Γ l A B} (IA : @IdRedTy@{i j k l} Γ l A B)
    : (LogRelId.IdRedTyPack.IdRedTyAdequate@{k l} (term := term) (Id := Id)) (LogRel@{i j k l} l) (toPack IA).
  Proof.
    econstructor; apply IA.(tyRed).
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Lemma beta_pack@{i j k l} {Γ l A B}
    {IA : (LogRelId.IdRedTyPack.IdRedTyPack@{k} (term := term) (Id := Id)) Γ A B}
    (IAad : (LogRelId.IdRedTyPack.IdRedTyAdequate@{k l} (term := term) (Id := Id)) (LogRel@{i j k l} l) IA) :
    toPack (from IAad) = IA.
  Proof. reflexivity. Qed.

  Lemma beta_ad@{i j k l} {Γ l A B}
    {IA : (LogRelId.IdRedTyPack.IdRedTyPack@{k} (term := term) (Id := Id)) Γ A B}
    (IAad : (LogRelId.IdRedTyPack.IdRedTyAdequate@{k l} (term := term) (Id := Id)) (LogRel@{i j k l} l) IA) :
    to (from IAad) = IAad.
  Proof. reflexivity. Qed.

  Lemma eta@{i j k l} {Γ l A B} (IA : @IdRedTy@{i j k l} Γ l A B) : from  (to IA) = IA.
  Proof. reflexivity. Qed.

  Definition IdRedTmEq {Γ l A B} (IA : @IdRedTy Γ l A B) :=
    LogRelId.IdRedTmEq.IdRedTmEq (term := term) (Id := Id) (Refl := Refl) (toPack IA).
  Definition IdPropEq {Γ l A B} (IA : @IdRedTy Γ l A B) :=
    LogRelId.IdRedTmEq.IdPropEq (term := term) (Id := Id) (Refl := Refl) (toPack IA).

  Definition LRId'@{i j k l} {l Γ A B} (IA : @IdRedTy@{i j k l} Γ l A B)
    : [ LogRel@{i j k l} l | Γ ||- A ≅ B] :=
    LRbuild (LRId (LogRelRec l) _ (to IA)).
End IdRedTy.

Arguments IdRedTy {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _}.

End IdRedTy.

Export IdRedTy(IdRedTy, Build_IdRedTy,IdRedTmEq,IdPropEq,LRId').

Notation "[ Γ ||-Id< l > A ≅ B ]" := (IdRedTy Γ l A B) (at level 0, Γ, l,  A, B at level 50).
Notation "[ Γ ||-Id< l > t : A | RA ]" := (IdRedTmEq (Γ:=Γ) (l:=l) (A:=A) RA t t) (at level 0, Γ, l, t, A, RA at level 50).
Notation "[ Γ ||-Id< l > t ≅ u : A | RA ]" := (IdRedTmEq (Γ:=Γ) (l:=l) (A:=A) RA t u) (at level 0, Γ, l, t, u, A, RA at level 50).

