(** The properties of typed reduction of terms that the logical
    relation asks of a typing instance and that mention no term
    constructor, for the systems built from LogRel-Coq, and the first
    lemmas on well-formed term reduction, which need nothing else. Each
    system's GenericTypingBundle.v re-exports them, names the class for
    its terms and untyped reduction, and bundles it with the properties
    of reduction that mention its term constructors.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/GenericTyping.v at commit 9ca549d: the fields redtm_wk,
    redtm_sound, redtm_ty_src, redtm_conv, redtm_refl and redtm_trans
    of the class RedTermProperties, made a class of their own, and the
    lemmas tmr_wf_l, redtm_red, redtmwf_red, redtmwf_refl and
    redtmwf_trans. Moved here from the copies of GenericTypingBundle.v
    and GenericConsequences.v in MLTT, MLTTSigmaId and
    MLTTSigmaId_WeakJ, with the terms made a parameter and the untyped
    reduction made an implicit argument. The lemma red_redtmwf_trans is
    from the file theories/LogicalRelation/Reduction.v at the same
    commit, moved here from LibLogRel.LogRelReductionLemmas and the
    copies in MLTTUniverses and MLTTTarget, so that D3 and D5 share
    it. The lemmas redtmwf_wk and redtmwf_conv, from
    theories/GenericTyping.v, which also need the class
    TypingBaseProperties, were moved here from
    LibLogRel.SigIdGenericConsequences and the copies in
    MLTTUniverses and MLTTTarget for the same reason.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel.Tactics,
    LibLogRel.JudgmentNotations, LibLogRel.GenericJudgments,
    LibLogRel.TypingBaseProperties,
    LibLogRel.AutoSubst, LibLogRel.Syntax.RenamingLaws,
    LibLogRel.Syntax.WellWeakening, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.LibLogRel Require Import Tactics JudgmentNotations
  GenericJudgments TypingBaseProperties.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws WellWeakening.
Import UnscopedNotations.

Section RedTermBaseProperties.

  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {Laws : RenamingLaws term} {red : term -> term -> Set}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}.

  Local Notation "[ t ⤳* t' ]" := (red t t').

  Class RedTermBaseProperties :=
  {
    redtm_wk {Γ Δ t u A} (ρ : Δ ≤ Γ) :
      [|- Δ ] -> [Γ |- t ⤳* u : A] -> [Δ |- t⟨ρ⟩ ⤳* u⟨ρ⟩ : A⟨ρ⟩] ;
    redtm_sound {Γ A t u} : [Γ |- t ⤳* u : A] -> [t ⤳* u] ;
    redtm_ty_src {Γ A t u} : [Γ |- t ⤳* u : A] -> [Γ |- t : A] ;
    redtm_conv {Γ t u A A'} :
      [Γ |- t ⤳* u : A] ->
      [Γ |- A ≅ A'] ->
      [Γ |- t ⤳* u : A'] ;
    redtm_refl {Γ A t } :
      [ Γ |- t : A] ->
      [Γ |- t ⤳* t : A] ;
    redtm_trans {Γ : list term} {A} ::
      Transitive (red_tm Γ A) ;
  }.

  Context `{!RedTermBaseProperties}.

  (** *** Properties of well-typed reduction of terms *)

  Lemma tmr_wf_l {Γ t u A} : [Γ |- t :⤳*: u : A] -> [Γ |- t : A].
  Proof.
    intros []; now eapply redtm_ty_src.
  Qed.

  Lemma redtm_red {Γ t u A} :
      [Γ |- t ⤳* u : A] ->
      [t ⤳* u].
  Proof.
    intros ?%redtm_sound.
    assumption.
  Qed.

  Definition redtmwf_red {Γ t u A} :
    [Γ |- t :⤳*: u : A] -> [t ⤳* u].
  Proof. intros []; now eapply redtm_red. Qed.

  Lemma redtmwf_refl {Γ a A} : [Γ |- a : A] -> [Γ |- a :⤳*: a : A].
  Proof.
    constructor; tea.
    now apply redtm_refl.
  Qed.

  #[global]
  Instance redtmwf_trans {Γ : list term} {A} : Transitive (TermRedWf Γ A). (*fun t u => [Γ |- t :⤳*: u : A]*)
  Proof.
    intros ??? [] []; unshelve econstructor; try etransitivity; tea.
  Qed.

  Lemma red_redtmwf_trans {Γ t u v A B} : [Γ |- A ≅ B] -> [Γ |- t ⤳* u : A] -> [Γ |- u :⤳*: v : B] -> [Γ |- t :⤳*: v : B].
  Proof.
    intros ?? []; constructor; tea; etransitivity; tea; now eapply redtm_conv.
  Qed.

  (** *** Weakening and conversion of well-formed reduction of terms,
      which also need the base properties of typing *)

  Context `{!TypingBaseProperties (term := term) (ta := ta)}.

  Definition redtmwf_wk {Γ Δ t u A} (ρ : Δ ≤ Γ) :
      [|- Δ ] -> [Γ |- t :⤳*: u : A] -> [Δ |- t⟨ρ⟩ :⤳*: u⟨ρ⟩ : A⟨ρ⟩].
  Proof.
    intros ? []; constructor; [now eapply ty_wk | now eapply redtm_wk].
  Qed.

  Definition redtmwf_conv {Γ} {t u A B} :
      [Γ |- t :⤳*: u : A] ->
      [Γ |- A ≅ B ] ->
      [Γ |- t :⤳*: u : B].
  Proof.
    intros [wfl red'] ?.
    constructor; [now eapply ty_conv | now eapply redtm_conv].
  Qed.

End RedTermBaseProperties.
