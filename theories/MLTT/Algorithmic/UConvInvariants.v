(** The invariants of the untyped algorithmic conversion of the MLTT
    core: for the rules comparing an abstraction, the typing of the
    premise and the conclusion, and for the neutral eliminators, the
    type at which the compared neutrals are convertible.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Algorithmic/UntypedConvSoundness.v at commit 9ca549d, its
    section PremisePreserve without the lemmas used only for
    termination and without the Σ and identity cases.

    System: MLTT. Layer: algorithms.
    Dependencies: LibLogRel.Utils, MLTT.Syntax.All, MLTT.GenericAll,
    MLTT.DeclarativeTyping, MLTT.DeclarativeInstances,
    MLTT.DeclarativeInduction,
    MLTT.TypingProperties.DeclarativeProperties,
    MLTT.TypingProperties.PropertiesDefinition,
    MLTT.TypingProperties.Stability, MLTT.TypingProperties.Boundary,
    MLTT.TypingProperties.ConvCtx, MLTT.TypingProperties.TypeInjectivity,
    MLTT.TypingProperties.NeutralConv,
    MLTT.TypingProperties.NeutralConvPER,
    MLTT.TypingProperties.DeclarativeInstance.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTT.Syntax Require Import All.
From Loquat.MLTT Require Import GenericAll DeclarativeTyping DeclarativeInstances
  DeclarativeInduction.
From Loquat.MLTT.TypingProperties Require Import DeclarativeProperties
  PropertiesDefinition Stability Boundary ConvCtx TypeInjectivity
  NeutralConv NeutralConvPER DeclarativeInstance.

Import DeclarativeTypingProperties.

Set Universe Polymorphism.

Section PremisePreserve.
  Context `{!TypingSubst de} `{!TypeConstructorsInj de}.

  (** ** Abstractions *)

  Lemma LamCongUAlg_prem0 Γ T A t A' t' :
    [Γ |-[ de ] tLambda A t : T] × [Γ |-[ de ] tLambda A' t' : T] ->
    ∑ B, [× [Γ ,, A |-[de] t : B], [Γ ,, A |- t' : B] & [Γ |-[de] tProd A B ≅ T]].
  Proof.
    intros [[? [[B [->]] Hconv]]%termGen' [? [[B' [->]] Hconv']]%termGen'].
    edestruct prod_ty_inj.
    {
     etransitivity ; [..|symmetry] ; [eapply Hconv'|eapply Hconv].
    }
    eexists ; split ; tea.
    econstructor ; tea.
    now eapply stability1.
  Qed.

  Lemma LamCongUAlg_concl Γ T A t A' t' B :
    [Γ |-[ de ] tLambda A t : T] × [Γ |-[ de ] tLambda A' t' : T] ->
    [Γ ,, A |-[de] t ≅ t' : B] ->
    [Γ |-[de] tProd A B ≅ T] ->
    [Γ |-[de] tLambda A t ≅ tLambda A' t' : T].
  Proof.
    intros [[? []]%LamCongUAlg_prem0 [_ Ht']]%dup ??.
    econstructor ; tea.
    econstructor ; tea.
    2: constructor.
    1-2: eapply prod_ty_inv ; boundary.
    eapply termGen' in Ht' as (?&[? [->]]&?).
    eapply prod_ty_inj.
    etransitivity ; tea.
    now symmetry.
  Qed.

  Lemma LamNeUAlg_prem0 Γ T A t n' :
    [Γ |-[ de ] tLambda A t : T] × [Γ |-[ de ] n' : T] ->
    ∑ B, [× [Γ ,, A |-[de] t : B], [Γ ,, A |- eta_expand n' : B] & [Γ |-[de] tProd A B ≅ T]].
  Proof.
    intros [[? [[B [->]] Hconv]]%termGen' ?].
    eexists ; split ; tea.
    eapply typing_eta'.
    now econstructor.
  Qed.

  Lemma LamNeUAlg_concl Γ T A t n' B :
    [Γ |-[ de ] tLambda A t : T] × [Γ |-[ de ] n' : T] ->
    [Γ ,, A |-[de] t ≅ eta_expand n' : B] ->
    [Γ |-[de] tProd A B ≅ T] ->
    [Γ |-[de] tLambda A t ≅ n' : T].
  Proof.
    intros [[? []]%LamNeUAlg_prem0 [_ Ht']]%dup ??.
    econstructor ; tea.
    etransitivity.
    2: eapply TermFunEta ; refold ; now econstructor.
    econstructor ; tea.
    2-3: constructor.
    all: eapply prod_ty_inv ; boundary.
  Qed.

  Lemma NeLamUAlg_prem0 Γ T n A' t' :
    [Γ |-[ de ] n : T] × [Γ |-[ de ] tLambda A' t' : T] ->
    ∑ B, [× [Γ ,, A' |-[de] eta_expand n : B], [Γ ,, A' |- t' : B] & [Γ |-[de] tProd A' B ≅ T]].
  Proof.
    intros [? [? [[B [->]] Hconv]]%termGen'].
    eexists ; split ; tea.
    eapply typing_eta'.
    now econstructor.
  Qed.

  Lemma NeLamUAlg_concl Γ T n A' t' B :
    [Γ |-[ de ] n : T] × [Γ |-[ de ] tLambda A' t' : T] ->
    [Γ ,, A' |-[de] eta_expand n ≅ t' : B] ->
    [Γ |-[de] tProd A' B ≅ T] ->
    [Γ |-[de] n ≅ tLambda A' t' : T].
  Proof.
    intros [[? []]%NeLamUAlg_prem0 [Ht _]]%dup ??.
    econstructor ; tea.
    etransitivity.
    1: symmetry ; eapply TermFunEta ; refold ; now econstructor.
    econstructor ; tea.
    2-3: constructor.
    all: eapply prod_ty_inv ; boundary.
  Qed.

  (** ** Neutral eliminators *)

  Lemma AppCongUAlg_bridge Γ T m n t u :
    [Γ |-[de] m ~ n : T] ->
    well_typed Γ (tApp m t) × well_typed Γ (tApp n u) ->
    ∑ A B,
      [Γ |-[de] T ≅ tProd A B] ×
      [Γ |-[ de ] m ~ n : tProd A B].
  Proof.
    intros Hal [[? [? [(A&B&[-> Hm])]]%termGen'] [? [? [(A'&B'&[->])]]%termGen']].
    unshelve epose proof (conv_neu_typing _ _ _ _ _ _ _) ; cycle -3 ; tea.
    do 2 eexists ; split ; tea.
    now econstructor.
  Qed.

  Lemma NatElimCongUAlg_bridge Γ T P hz hs n P' hz' hs' n' :
    [Γ |-[de] n ~ n' : T] ->
    well_typed Γ (tNatElim P hz hs n) × well_typed Γ (tNatElim P' hz' hs' n') ->
    [Γ |-[de] T ≅ tNat] × [Γ |-[ de ] n ~ n' : tNat].
  Proof.
    intros ? [[? [? [[-> ??? Hn]]]%termGen'] [? [? [[->]]]%termGen']].
    unshelve epose proof (conv_neu_typing _ _ _ _ _ _ _) ; cycle -3 ; tea.
    split ; tea.
    now econstructor.
  Qed.

  Lemma EmptyElimCongUAlg_bridge Γ T P n P' n' :
    [Γ |-[de] n ~ n' : T] ->
    well_typed Γ (tEmptyElim P n) × well_typed Γ (tEmptyElim P' n') ->
    [Γ |-[de] T ≅ tEmpty] × [Γ |-[ de ] n ~ n' : tEmpty].
  Proof.
    intros ? [[? [? [[-> ? Hn]]]%termGen'] [? [? [[->]]]%termGen']].
    unshelve epose proof (conv_neu_typing _ _ _ _ _ _ _) ; cycle -3 ; tea.
    split ; tea.
    now econstructor.
  Qed.

End PremisePreserve.
