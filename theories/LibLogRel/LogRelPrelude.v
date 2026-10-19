(** The structures the logical relations of the systems built from
    LogRel-Coq are built from, generic over the terms: packs of term
    equalities and their adequacy to a reducibility relation, with the
    hint database of the logical relation, and the classes that give
    access to the weak-head normal forms of reducible types and terms. Each system's
    LogicalRelation/Definition/Prelude.v re-exports them beside its
    reducibility relations, whose type the relation here is given by.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Prelude.v at commit 9ca549d:
    the hint database logrel, LRPack, LRPackAdequate, LRAdequate,
    WhRedTyRel, WhRedTm and WhRedTmRel. Moved here from the copies of
    that file in MLTT, MLTTSigmaId and MLTTSigmaId_WeakJ, with the terms
    made a parameter, the normal-form predicates made implicit
    arguments of the classes, and the type of the relation written out
    in place of RedRel.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel.NotationsLogRel,
    LibLogRel.JudgmentNotations, LibLogRel.GenericJudgments, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.LibLogRel Require Import NotationsLogRel JudgmentNotations
  GenericJudgments.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.

Create HintDb logrel.
#[global] Hint Constants Opaque : logrel.
#[global] Hint Variables Transparent : logrel.
Ltac logrel := eauto with logrel.

(** Note: modules are used as a hackish solution to provide a form of namespaces for record projections. *)

(** ** Preliminaries *)

(** A reducibility relation R, of type
  [list term -> term -> term -> (term -> term -> Type@{i}) -> Type@{j}]
  (each system's RedRel), says by R Γ A B eqTm that A is reducibly
  convertible to B in Γ, with reducible term equality eqTm. *)

(** An LRPack contains the data corresponding to the codomain of RedRel seen as a functional relation. *)

Module LRPack.

  Record LRPack@{i} {term : Set} {Γ : list term} {A B : term} :=
  {
    eqTm :  term -> term -> Type@{i};
  }.

  Arguments LRPack {_} _ _ _.

End LRPack.

Export LRPack(LRPack,Build_LRPack).

(* Notation "[ P | Γ ||- A ≅ B ]" := (@LRPack.eqTy Γ A P B). *)
Notation "[ P | Γ ||- t : A ]" := (@LRPack.eqTm _ Γ A A P t t).
Notation "[ P | Γ ||- t ≅ u : A ]" := (@LRPack.eqTm _ Γ A _ P t u).
Notation "[ P | Γ ||- t ≅ u : A ≅ B ]" := (@LRPack.eqTm _ Γ A B P t u).

(** An LRPack is adequate wrt. a RedRel when its unpacked eqTm component is. *)
Definition LRPackAdequate@{i j} {term : Set} {Γ : list term}
  (R : list term -> term -> term -> (term -> term -> Type@{i}) -> Type@{j})
  {A B : term} (P : LRPack@{i} Γ A B) : Type@{j} :=
  R Γ A B P.(LRPack.eqTm).

Arguments LRPackAdequate _ _ _ _ /.

Module LRAd.

  Record > LRAdequate@{i j} {term : Set} {Γ : list term}
    {R : list term -> term -> term -> (term -> term -> Type@{i}) -> Type@{j}}
    {A B : term} : Type :=
  {
    pack :> LRPack@{i} Γ A B ;
    adequate :> LRPackAdequate@{i j} R pack
  }.

  Arguments LRAdequate {_} _ _ _ _.
  Arguments Build_LRAdequate {_ _ _ _ _ _}.

End LRAd.

Export LRAd(LRAdequate,Build_LRAdequate).
(* These coercions would be defined using the >/:> syntax in the definition of the record,
  but this fails here due to the module being only partially exported *)
Coercion LRAd.pack : LRAdequate >-> LRPack.
Coercion LRAd.adequate : LRAdequate >-> LRPackAdequate.

Notation "[ R | Γ ||- A ≅ B ]"              := (@LRAdequate _ Γ R A B).
Notation "[ R | Γ ||- t ≅ u : A | RA ]" := (RA.(@LRAd.pack _ Γ R A _).(LRPack.eqTm) t u).
Notation "[ R | Γ ||- t ≅ u : A ≅ B | RA ]" := (RA.(@LRAd.pack _ Γ R A B).(LRPack.eqTm) t u).

(** ** Uniform interface to access the wh normal form of type/term reducibility relations *)

(** The predicates of weak-head normal types and terms are each
    system's, and are implicit arguments that each system's Prelude.v
    names. *)

Section WhRed.

  Context {term : Set} {isType whnf : term -> Type}.

  Class WhRedTyRel `{ta : tag} `{!WfType term ta} `{!RedType term ta} `{!ConvType term ta}
    (Γ : list term) (P : term -> term -> Type) := {
    whredtyL : forall {A B}, P A B -> TypeRedWhnf isType Γ A ;
    whredtyR : forall {A B}, P A B -> TypeRedWhnf isType Γ B ;
    whredty_conv : forall {A B} (h : P A B), [Γ |-[ta] (whredtyL h).(tyred_whnf) ≅ (whredtyR h).(tyred_whnf)] ;
  }.

  Class WhRedTm `{ta : tag} `{!Typing term ta} `{!RedTerm term ta}
    (Γ : list term) (A : term) (P : term -> Type) :=
    whredtm : forall {t}, P t -> TermRedWhnf whnf Γ A t.

  Class WhRedTmRel `{ta : tag} `{!Typing term ta} `{!RedTerm term ta} `{!ConvTerm term ta}
    (Γ : list term) (A : term) (P : term -> term -> Type) := {
    whredtmL : forall {t u}, P t u -> TermRedWhnf whnf Γ A t ;
    whredtmR : forall {t u}, P t u -> TermRedWhnf whnf Γ A u ;
    whredtm_conv : forall {t u} (h : P t u), [Γ |- (whredtmL h).(tmred_whnf) ≅ (whredtmR h).(tmred_whnf) : A] ;
  }.

End WhRed.
