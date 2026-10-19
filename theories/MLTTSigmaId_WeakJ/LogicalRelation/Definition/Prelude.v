(** The structures the logical relation of D2-W is built from:
    reducibility relations as graphs, and access to the weak-head
    normal forms of reducible types and terms. Packs of term
    equalities, their adequacy and the hint database logrel are generic
    over the terms and come from LibLogRel.LogRelPrelude, which this
    file re-exports.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Prelude.v at commit 9ca549d.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId_WeakJ.Syntax.All,
    MLTTSigmaId_WeakJ.GenericAll, MLTTSigmaId_WeakJ.NotationsLogRel,
    LibLogRel.LogRelPrelude, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll NotationsLogRel.
From Loquat.LibLogRel Require Export LogRelPrelude.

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

Class WhRedTyRel `{ta : tag} `{WfType ta} `{RedType ta} `{ConvType ta} Γ (P : term -> term -> Type) := {
  whredtyL : forall {A B}, P A B -> [Γ |- A ↘ ] ;
  whredtyR : forall {A B}, P A B -> [Γ |- B ↘ ] ;
  whredty_conv : forall {A B} (h : P A B), [Γ |-[ta] (whredtyL h).(tyred_whnf) ≅ (whredtyR h).(tyred_whnf)] ;
}.

Class WhRedTm `{ta : tag} `{Typing ta} `{RedTerm ta} Γ A (P : term -> Type) := whredtm : forall {t}, P t -> [Γ |- t ↘ A ].
Class WhRedTmRel `{ta : tag} `{Typing ta} `{RedTerm ta} `{ConvTerm ta} Γ A (P : term -> term -> Type) := {
  whredtmL : forall {t u}, P t u -> [Γ |- t ↘ A ] ;
  whredtmR : forall {t u}, P t u -> [Γ |- u ↘ A ] ;
  whredtm_conv : forall {t u} (h : P t u), [Γ |- (whredtmL h).(tmred_whnf) ≅ (whredtmR h).(tmred_whnf) : A] ;
}.
