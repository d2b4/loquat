(** The structures the logical relations of the systems built from
    LogRel-Coq are built from, generic over the terms: packs of term
    equalities and their adequacy to a reducibility relation, with the
    hint database of the logical relation. Each system's
    LogicalRelation/Definition/Prelude.v re-exports them beside its
    reducibility relations, whose type the relation here is given by.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Prelude.v at commit 9ca549d:
    the hint database logrel, LRPack, LRPackAdequate and LRAdequate.
    Moved here from the copies of that file in MLTT, MLTTSigmaId and
    MLTTSigmaId_WeakJ, with the terms made a parameter and the type of
    the relation written out in place of RedRel.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel.NotationsLogRel, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.LibLogRel Require Import NotationsLogRel.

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
