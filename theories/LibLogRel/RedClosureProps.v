(** Typed reduction of the systems built from LogRel-Coq, generic over
    the terms and over the declarative judgments of one tag: a typed
    reduction [RedClosureClass] (GenericJudgments.v), a typing of its
    source, an untyped reduction and a conversion, gives the untyped
    reduction and the conversion, changes its type along a conversion,
    and composes. The few declarative rules the proofs use are the
    class RedClosureLaws stated here, of which each system gives an
    instance from its rules; the weakening of typed reduction, and the
    reductions that name a type former, stay with each system.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/DeclarativeProperties.v at commit 9ca549d,
    the lemmas redtmdecl_red to RedTypeTrans, moved here from the
    copies of TypingProperties/DeclarativeBoundaries.v in MLTT,
    MLTTSigmaId, MLTTSigmaId_WeakJ, MLTTUniverses and MLTTTarget.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.LibLogRel Require Import JudgmentNotations GenericJudgments.

Section RedClosureProps.
  Context {term : Set} `{ta : tag}
    `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta}
    {red : term -> term -> Set}.

  Local Notation RC := (RedClosureClass (ta := ta) red).

  (** The rules the proofs use: conversion of a typing and of a
      conversion along a conversion of types, transitivity of the
      conversions, and of untyped reduction. *)
  Class RedClosureLaws := {
    rcl_ty_conv {Γ t A A'} : [Γ |- t : A] -> [Γ |- A ≅ A'] -> [Γ |- t : A'] ;
    rcl_convtm_conv {Γ t u A A'} :
      [Γ |- t ≅ u : A] -> [Γ |- A ≅ A'] -> [Γ |- t ≅ u : A'] ;
    rcl_convty_trans {Γ A B C} :
      [Γ |- A ≅ B] -> [Γ |- B ≅ C] -> [Γ |- A ≅ C] ;
    rcl_convtm_trans {Γ t u v A} :
      [Γ |- t ≅ u : A] -> [Γ |- u ≅ v : A] -> [Γ |- t ≅ v : A] ;
    rcl_red_trans {t u v} : red t u -> red u v -> red t v
  }.

  (** Each lemma takes the instance of the system, which fixes the
      untyped reduction where a caller's goal does not. *)

  (** ** Typed reduction implies untyped reduction *)

  Lemma redtmdecl_red {L : RedClosureLaws} Γ t u A : RC Γ (isterm A) t u -> red t u.
  Proof. apply reddecl_red. Qed.

  Lemma redtydecl_red {L : RedClosureLaws} Γ A B : RC Γ istype A B -> red A B.
  Proof. apply reddecl_red. Qed.

  (** ** Inclusion of typed reduction in conversion *)

  Definition RedConvC {L : RedClosureLaws} {Γ t u K} : RC Γ K t u -> ConvClass Γ K t u.
  Proof. apply reddecl_conv. Qed.

  Definition RedConvTeC {L : RedClosureLaws} {Γ t u A} : RC Γ (isterm A) t u -> [Γ |- t ≅ u : A].
  Proof. exact (RedConvC (K := isterm A)). Qed.

  Definition RedConvTyC {L : RedClosureLaws} {Γ A B} : RC Γ istype A B -> [Γ |- A ≅ B].
  Proof. exact (RedConvC (K := istype)). Qed.

  (** ** A typed reduction at a convertible type *)

  Lemma redtmdecl_conv {L : RedClosureLaws} Γ t u A A' :
    RC Γ (isterm A) t u -> [Γ |- A ≅ A'] -> RC Γ (isterm A') t u.
  Proof.
    intros [] ?; split.
    - now eapply rcl_ty_conv.
    - assumption.
    - now eapply rcl_convtm_conv.
  Qed.

  (** ** Transitivity *)

  Lemma redtmdecl_trans {L : RedClosureLaws} Γ A : Transitive (RC Γ (isterm A)).
  Proof.
    intros t u r [] []; split.
    - assumption.
    - now eapply rcl_red_trans.
    - now eapply rcl_convtm_trans.
  Qed.

  Lemma redtydecl_trans {L : RedClosureLaws} Γ : Transitive (RC Γ istype).
  Proof.
    intros t u r [] []; split.
    - assumption.
    - now eapply rcl_red_trans.
    - now eapply rcl_convty_trans.
  Qed.

End RedClosureProps.

