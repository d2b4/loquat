(** The properties of typed reduction of types that the logical
    relation asks of a typing instance of the systems built from
    LogRel-Coq and that mention no term former, the class
    RedTypeProperties, with the first lemmas on well-formed type
    reduction, which need nothing else; and, as the class
    RedTypeTermProperties, the reduction of a term at the universe as a
    type, for D1, D2 and D2-W, whose one universe it names. Each
    system's GenericTypingBundle.v re-exports them, names the classes
    for its terms, universe and untyped reduction, and bundles them
    with the properties that mention its term constructors: D3's and
    D5's reduce a type at a universe only under a decoding.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/GenericTyping.v at commit 9ca549d: the class
    RedTypeProperties, its field redty_term made a class of its own on
    2026-10-22, and the lemmas tyr_wf_l, redty_red, redtywf_red,
    redtywf_refl and redtywf_trans. Moved here from the copies of
    GenericTypingBundle.v and GenericConsequences.v in MLTT,
    MLTTSigmaId and MLTTSigmaId_WeakJ, with the terms made a parameter
    and the universe and the untyped reduction made implicit
    arguments. The lemma red_redtywf_trans is from the file
    theories/LogicalRelation/Reduction.v at the same commit, moved here
    from LibLogRel.LogRelReductionLemmas and the copies in
    MLTTUniverses and MLTTTarget, so that D3 and D5 share it.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel.Tactics,
    LibLogRel.JudgmentNotations, LibLogRel.GenericJudgments,
    LibLogRel.AutoSubst, LibLogRel.Syntax.RenamingLaws,
    LibLogRel.Syntax.WellWeakening, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.LibLogRel Require Import Tactics JudgmentNotations
  GenericJudgments.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws WellWeakening.
Import UnscopedNotations.

Section RedTypeProperties.

  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {Laws : RenamingLaws term} {U : term} {red : term -> term -> Set}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}.

  Local Notation "[ t ⤳* t' ]" := (red t t').

  Class RedTypeProperties :=
  {
    redty_wk {Γ Δ A B} (ρ : Δ ≤ Γ) :
      [|- Δ ] -> [Γ |- A ⤳* B] -> [Δ |- A⟨ρ⟩ ⤳* B⟨ρ⟩] ;
    redty_sound {Γ A B} : [Γ |- A ⤳* B] -> [A ⤳* B] ;
    redty_ty_src {Γ A B} : [Γ |- A ⤳* B] -> [Γ |- A] ;
    redty_refl {Γ A} :
      [ Γ |- A] ->
      [Γ |- A ⤳* A] ;
    redty_trans {Γ : list term} ::
      Transitive (red_ty Γ) ;
  }.

  (** The typed reduction of a term at the universe is one of types: a
      class of its own, since D3 and D5 have a universe at each level
      and reduce a type at one only under a decoding. *)
  Class RedTypeTermProperties :=
  {
    redty_term {Γ A B} :
      [ Γ |- A ⤳* B : U] -> [Γ |- A ⤳* B ] ;
  }.

  Context `{!RedTypeProperties}.

  (** *** Properties of well-typed reduction of types *)

  Lemma tyr_wf_l {Γ A B} : [Γ |- A :⤳*: B] -> [Γ |- A].
  Proof.
    intros []; now eapply redty_ty_src.
  Qed.

  Lemma redty_red {Γ A B} :
      [Γ |- A ⤳* B] -> [ A ⤳* B ].
  Proof.
    intros ?%redty_sound.
    assumption.
  Qed.

  Lemma redtywf_red {Γ A B} : [Γ |- A :⤳*: B] -> [A ⤳* B].
  Proof.
    intros []; now eapply redty_red.
  Qed.

  Lemma redtywf_refl {Γ A} : [Γ |- A] -> [Γ |- A :⤳*: A].
  Proof.  constructor; tea; now apply redty_refl.  Qed.

  #[global]
  Instance redtywf_trans {Γ : list term} : Transitive (TypeRedWf Γ). (* fun A B => [Γ |- A :⤳*: B] *)
  Proof.
    intros ??? [] []; unshelve econstructor; try etransitivity; tea.
  Qed.

  Lemma red_redtywf_trans {Γ A B C} : [Γ |- A ⤳* B] -> [Γ |- B :⤳*: C] -> [Γ |- A :⤳*: C].
  Proof.
    intros ? []; constructor; tea; now etransitivity.
  Qed.

End RedTypeProperties.
