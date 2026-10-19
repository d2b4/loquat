(** The generic definitions over any typing instance of D2-W:
    reduction to weak-head normal form and reduction at a class. The
    judgments bundled with their side conditions, well-typed
    substitutions, context conversion and typing and conversion at a
    class are generic over the terms and come from
    LibLogRel.GenericJudgments, which this file re-exports.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/GenericTyping.v at commit 9ca549d; the rest of that file is
    in the other MLTTSigmaId_WeakJ.Generic files.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: LibLogRel.GenericJudgments, MLTTSigmaId_WeakJ.Syntax.All, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses ssrbool.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Export GenericJudgments.

(** In order to factor the work, the logical relation is defined over a generic
notion of typing (and conversion),
and its properties are established given abstract properties
of this generic notion. This way, we can instantiate the logical relation multiple
times with different instances of this abstract notion of typing, gathering more
and more properties. *)

(**
More precisely, an instance consists of giving notions of
- context well-formation [|- Γ]
- type well-formation [Γ |- A]
- term well-formation [Γ |- t : A]
- convertibility of types [Γ |- A ≅ B]
- convertibility of terms [Γ |- t ≅ u : A]
- neutral convertibility of terms [Γ |- m ~ n : A]
- (multi-step, weak-head) reduction of types [Γ |- A ⤳* B]
- (multi-step, weak-head) reduction of terms [Γ |- t ⤳* u : A]
*)

(** ** Generic definitions *)

(** These can be defined over typing and conversion in a generic way. *)

Section RedDefinitions.

  Context `{ta : tag}
    `{!WfContext ta} `{!WfType ta} `{!Typing ta}
    `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
    `{!RedType ta} `{!RedTerm ta}.

  (** *** Bundling of a predicate with side-conditions *)

  Record TypeRedWhnf {Γ : context} {A : term} : Type :=
    {
      tyred_whnf : term ;
      tyred_whnf_red :> TypeRedWf Γ A tyred_whnf ;
      tyred_whnf_isType :> isType tyred_whnf
    }.


  Record TermRedWhnf {Γ : context} {A t : term} : Type :=
    {
      tmred_whnf : term ;
      tmred_whnf_red :> TermRedWf Γ A t tmred_whnf ;
      tmred_whnf_whnf :> whnf tmred_whnf
    }.

  Record RedClosureClass (Γ : context) (A : class) (t u : term) := {
    reddecl_typ : match A with istype => [Γ |- t] | isterm A => [Γ |- t : A] end;
    reddecl_red : RedClosureAlg t u;
    reddecl_conv : ConvClass Γ A t u ;
  }.

  Inductive isWfFun (Γ : context) (A B : term) : term -> Set :=
    LamWfFun : forall A' t : term,
      [Γ |- A'] -> [Γ |- A ≅ A'] -> [Γ,, A |- t : B] (*-> [Γ,, A' |- t : B] *) -> isWfFun Γ A B (tLambda A' t)
  | NeWfFun : forall f : term, [Γ |- f ~ f : tProd A B] -> isWfFun Γ A B f.

  Inductive isWfPair (Γ : context) (A B : term) : term -> Set :=
    PairWfPair : forall A' B' a b : term,
      [Γ |- A'] ->
      [Γ |- A ≅ A'] ->
      [Γ |- a : A] ->
      [Γ |- B[a..]] ->
      [Γ |- B'[a..]] ->
      [Γ |- B[a..] ≅ B'[a..]] ->
      [Γ |- b : B[a..]] ->
      isWfPair Γ A B (tPair A' B' a b)
  | NeWfPair : forall n : term, [Γ |- n ~ n : tSig A B] -> isWfPair Γ A B n.


End RedDefinitions.

Arguments TypeRedWhnf : clear implicits.
Arguments TypeRedWhnf {_ _ _}.
Arguments TermRedWhnf : clear implicits.
Arguments TermRedWhnf {_ _ _}.

Notation "[ Γ |- A ↘ ]" := (TypeRedWhnf Γ A) (only parsing) : typing_scope.
Notation "[ Γ |-[ ta  ] A ↘ ]" := (TypeRedWhnf (ta := ta) Γ A) : typing_scope.
Notation "[ Γ |- t ↘ A ]" := (TermRedWhnf Γ A t) (only parsing ): typing_scope.
Notation "[ Γ |-[ ta  ] t ↘ A ]" := (TermRedWhnf (ta := ta) Γ A t) : typing_scope.

#[export] Hint Resolve Build_TypeRedWhnf Build_TermRedWhnf : gen_typing.

#[export] Hint Extern 1 =>
  now unshelve first [ eapply tyred_whnf_red|eapply tmred_whnf_red
    | eapply tyred_whnf_isType| eapply tmred_whnf_whnf] : gen_typing.
