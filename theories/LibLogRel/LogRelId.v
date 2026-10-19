(** The reducibility of identity types and of terms at them,
    reflexivity proofs of reducibly convertible terms and neutrals, for
    the logical relations of the systems built from LogRel-Coq that
    have identity types, generic over the terms. Each system's
    LogicalRelation/Definition/Id.v re-exports these definitions, names
    them for its identity type and reflexivity, and gives IdPropEq_isId
    and the access to weak-head normal forms, whose proofs use its
    normal-form constructors.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Id.v at commit 9ca549d: the
    records IdRedTyPack and IdRedTyAdequate, outTy, the inductive
    IdPropEq and the record IdRedTmEq.
    Moved here from the copies of that file in MLTTSigmaId and
    MLTTSigmaId_WeakJ, with the terms made a parameter, the identity
    type and reflexivity made implicit arguments, and the type of the
    reducibility relation written out in place of RedRel.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel.JudgmentNotations, LibLogRel.GenericJudgments,
    LibLogRel.NotationsLogRel, LibLogRel.LogRelPrelude,
    LibLogRel.LogRelNe, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.LibLogRel Require Import JudgmentNotations GenericJudgments
  NotationsLogRel LogRelPrelude LogRelNe.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.


(** ** Logical relation for Identity types *)

Module IdRedTyPack.

  Record IdRedTyPack@{i} {term : Set} {Id : term -> term -> term -> term}
    `{ta : tag} `{!WfContext term ta} `{!WfType term ta} `{!RedType term ta}
    `{!ConvType term ta}
    {Γ : list term} {A B : term}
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
    tyRed : LRPack@{i} Γ tyL tyR ;
    lhsRed : [ tyRed | Γ ||- lhsL ≅ lhsR : _ ] ;
    rhsRed : [ tyRed | Γ ||- rhsL ≅ rhsR : _ ] ;
    (* Bake in PER property for reducible conversion at ty  to cut dependency cycles *)
    tyPER : PER tyRed.(LRPack.eqTm) ;
  }.

  Record IdRedTyAdequate@{i j} {term : Set} {Id : term -> term -> term -> term}
    `{ta : tag} `{!WfContext term ta} `{!WfType term ta} `{!RedType term ta}
    `{!ConvType term ta}
    {Γ : list term} {A B : term}
    {R : list term -> term -> term -> (term -> term -> Type@{i}) -> Type@{j}}
    {IA : IdRedTyPack@{i} (Id:=Id) (Γ:=Γ) (A:=A) (B:=B)} :=
    {
      tyAd : LRPackAdequate@{i j} R IA.(tyRed) ;
    }.

  Arguments IdRedTyPack {_ _ _ _ _ _ _}.
  Arguments IdRedTyAdequate {_ _ _ _ _ _ _ _ _ _}.

  Definition outTy {term : Set} {Id : term -> term -> term -> term}
    `{ta : tag} `{!WfContext term ta} `{!WfType term ta} `{!RedType term ta}
    `{!ConvType term ta} {Γ A B} : IdRedTyPack (Id:=Id) Γ A B -> term :=
    fun IA => Id IA.(tyL) IA.(lhsL) IA.(rhsL).

  Arguments outTy {_ _ _ _ _ _ _ _ _ _} _ /.

End IdRedTyPack.

Export IdRedTyPack(IdRedTyPack, Build_IdRedTyPack, IdRedTyAdequate, Build_IdRedTyAdequate).


Module IdRedTmEq.
Section IdRedTmEq.
  Universe i.
  Context {term : Set} {Id : term -> term -> term -> term} {Refl : term -> term -> term}
    `{ta : tag} `{!WfContext term ta} `{!WfType term ta} `{!ConvType term ta}
    `{!RedType term ta} `{!Typing term ta} `{!ConvNeuConv term ta} `{!ConvTerm term ta}
    `{!RedTerm term ta} {Γ : list term} {A B: term} {IA : IdRedTyPack@{i} (Id:=Id) Γ A B}.

  Inductive IdPropEq : term -> term -> Type :=
  | reflReq {A A' x x'} :
    [Γ |- A] ->
    [Γ |- A'] ->
    [Γ |- x : A] ->
    [Γ |- x' : A'] ->
    [Γ |- IA.(IdRedTyPack.tyL) ≅ A] ->
    [Γ |- IA.(IdRedTyPack.tyL) ≅ A'] ->
    [IA.(IdRedTyPack.tyRed) | _ ||- IA.(IdRedTyPack.lhsL) ≅ x : _ ] ->
    [IA.(IdRedTyPack.tyRed) | _ ||- IA.(IdRedTyPack.lhsL) ≅ x' : _ ] ->
    [IA.(IdRedTyPack.tyRed) | _ ||- IA.(IdRedTyPack.rhsL) ≅ x : _ ] ->
    [IA.(IdRedTyPack.tyRed) | _ ||- IA.(IdRedTyPack.rhsL) ≅ x' : _ ] ->
    IdPropEq (Refl A x) (Refl A' x')
  | neReq {ne ne'} : NeNf.RedTmEq Γ (IdRedTyPack.outTy IA) ne ne' -> IdPropEq ne ne'.


  Record IdRedTmEq  {t u : term} : Type :=
    Build_IdRedTmEq {
      nfL : term ;
      nfR : term ;
      redL : [Γ |- t :⤳*: nfL : IdRedTyPack.outTy IA ] ;
      redR : [Γ |- u :⤳*: nfR : IdRedTyPack.outTy IA ] ;
      eq : [Γ |- nfL ≅ nfR : IdRedTyPack.outTy IA] ;
      prop : IdPropEq nfL nfR ;
  }.

End IdRedTmEq.
Arguments IdRedTmEq {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _}.
Arguments IdPropEq {_ _ _ _ _ _ _ _ _ _ _ _ _}.
End IdRedTmEq.

Export IdRedTmEq(IdRedTmEq,Build_IdRedTmEq, IdPropEq).
