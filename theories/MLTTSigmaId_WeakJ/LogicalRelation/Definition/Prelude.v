(** The structures the logical relation of D2-W is built from:
    reducibility relations as graphs, and access to the weak-head
    normal forms of reducible types and terms. Packs of term
    equalities, their adequacy, the hint database logrel and the
    classes of access to normal forms are generic over the terms and
    come from LibLogRel.LogRelPrelude, which this file re-exports; the
    classes are named here for this system's terms.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Prelude.v at commit 9ca549d.
    The access to weak-head normal forms of the reducibility of the
    universe, neutral types, natural numbers and the empty type, and
    of terms at the universe, neutral types and the empty type, comes
    from LibLogRel.LogRelWhRedTy and LibLogRel.LogRelWhRedTm, which
    this file re-exports with LibLogRel.LogRelPrelude; it uses this
    system's instance of WhTypeLaws, given here.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId_WeakJ.Syntax.All,
    MLTTSigmaId_WeakJ.GenericAll, LibLogRel.NotationsLogRel,
    LibLogRel.LogRelPrelude, LibLogRel.LogRelWhRedTy,
    LibLogRel.LogRelWhRedTm, LibLogRel.WhRenLaws, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll.
From Loquat.LibLogRel Require Export LogRelPrelude LogRelWhRedTy
  LogRelWhRedTm WhRenLaws.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.

(** ** Preliminaries *)

(** Instead of using induction-recursion, we encode simultaneously the fact that a type is reducible,
  and the graph of its decoding, as a single inductive relation.
  Concretely, the type of our reducibility relation is the following RedRel:
  for some R : RedRel, R Γ A B eqTm says
  that according to R, A is reducibly convertible to B in Γ and the associated reducible term equality
  is eqTm.
  One should think of RedRel as a functional relation taking three arguments (Γ, A and B) and returning
  eqTm as an output. *)

  Definition RedRel@{i j} :=
  context               ->
  term                  ->
  term                  ->
  (term -> term -> Type@{i}) ->
  Type@{j}.

(** ** Uniform interface to access the wh normal form of type/term reducibility relations *)

(** The classes are generic over the terms and come from
    LibLogRel.LogRelPrelude; they are named here for this system's
    terms and normal forms. *)

Notation WhRedTyRel := (LogRelPrelude.WhRedTyRel (term := term) (isType := isType)).
Notation WhRedTm := (LogRelPrelude.WhRedTm (term := term) (whnf := whnf)).
Notation WhRedTmRel := (LogRelPrelude.WhRedTmRel (term := term) (whnf := whnf)).

(** The access to the weak-head normal forms of the reducibility of the
    universe, neutral types, natural numbers and the empty type, and of
    terms at them but the natural numbers, is generic over the terms
    and comes from LibLogRel.LogRelWhRedTy and LibLogRel.LogRelWhRedTm,
    which this file re-exports; it uses these facts of this system's
    weak-head normal types, and the instance WhRedLaws_term of
    GenericDeterminism.v. *)

#[export] Instance WhTypeLaws_term : WhTypeLaws isType isPosType whne :=
  {| isType_U := UnivType ; isType_Prod _ _ := ProdType ;
     isType_Nat := NatType ; isType_Empty := EmptyType ;
     isType_Sig _ _ := SigType ; isType_Id _ _ _ := IdType ;
     isType_whne _ := NeType ;
     isPosType_U := UnivPos ; isPosType_Nat := NatPos ;
     isPosType_Empty := EmptyPos ; isPosType_Id _ _ _ := IdPos ;
     isPosType_whne _ := NePos |}.

(** Weak-head normal forms are stable under renaming
    (LibLogRel.WhRenLaws), by Syntax/NormalFormsRen.v. *)

#[export] Instance WhRenLaws_term : WhRenLaws isType isPosType whnf whne :=
  {| whne_ren_iff := whne_ren ; whnf_ren_iff := whnf_ren ;
     isType_ren_iff := isType_ren ; isPosType_ren_iff := isPosType_ren |}.
