(** Properties of the declarative neutral conversion of the MLTT core:
    stability under weakening, soundness, boundaries, generation and
    reflexivity, and the equivalence of injectivity of neutral
    destructors with completeness of neutral conversion.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/NeutralConvProperties.v at commit
    9ca549d, its section NeuConvProperties up to conv_neu_refl, without
    the cases of projections and J.

    System: MLTT. Layer: syntactic metatheory.
    Dependencies: LibLogRel.Utils, MLTT.Syntax.All, MLTT.GenericAll,
    MLTT.DeclarativeTyping, MLTT.DeclarativeInstances,
    MLTT.DeclarativeInduction,
    MLTT.TypingProperties.DeclarativeProperties,
    MLTT.TypingProperties.DeclarativeBoundaries,
    MLTT.TypingProperties.PropertiesDefinition,
    MLTT.TypingProperties.SubstConsequences,
    MLTT.TypingProperties.Stability, MLTT.TypingProperties.Boundary,
    MLTT.TypingProperties.ConvCtx, MLTT.TypingProperties.TypeInjectivity,
    Stdlib, Equations.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Equations Require Import Equations.
From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTT.Syntax Require Import All.
From Loquat.MLTT Require Import GenericAll DeclarativeTyping DeclarativeInstances
  DeclarativeInduction.
From Loquat.MLTT.TypingProperties Require Import DeclarativeProperties
  DeclarativeBoundaries PropertiesDefinition SubstConsequences Stability
  Boundary ConvCtx TypeInjectivity.

Set Printing Primitive Projection Parameters.

Import DeclarativeTypingData.

(** ** Properties of neutral conversion *)

(** Some of these properties need injectivity of type constructors. *)

Section NeuConvProperties.
  Context `{!TypingSubst de} `{!TypeConstructorsInj de}.

  Lemma conv_neu_wk Γ Δ (ρ : Δ ≤ Γ) A m n :
    [|- Δ] ->
    [Γ |- m ~ n : A] ->
    [Δ |- m⟨ρ⟩ ~ n⟨ρ⟩ : A⟨ρ⟩].
  Proof.
    intros HΔ.
    induction 1 ; eauto.
    - econstructor ; eauto.
      now eapply in_ctx_wk.
    - cbn in * ; eapply convne_meta_conv.
      3: reflexivity.
      1: econstructor ; eauto.
      2: now bsimpl.
      now eapply typing_wk.

    - erewrite (subst_ren_wk_up (A := tNat)).
      econstructor ; eauto.
      + erewrite <- !(wk_up_ren_on _ _ _ tNat).
        eapply typing_wk ; eauto.
        econstructor ; cbn ; eauto.
        now econstructor.
      + eapply convtm_meta_conv.
        1: eapply typing_wk ; eauto.
        all: now bsimpl.
      + eapply convtm_meta_conv.
        1: eapply typing_wk ; eauto.
        all: unfold elimSuccHypTy ; now bsimpl.

    - erewrite subst_ren_wk_up.
      econstructor ; eauto.
      erewrite <- !(wk_up_ren_on _ _ _ tEmpty).
      eapply typing_wk ; eauto.
      econstructor ; cbn ; eauto.
      now econstructor.

    - econstructor ; eauto.
      now eapply typing_wk.
  Qed.

  Lemma conv_neu_sound Γ A m n :
    [Γ |- m ~ n : A] ->
    [Γ |- m ≅ n : A].
  Proof.
    induction 1 ; econstructor ; eauto.
    now econstructor.
  Qed.

  Lemma boundary_neu_conv_l Γ A m n :
    [Γ |- m ~ n : A] ->
    [Γ |- m : A].
  Proof.
    intros ?%conv_neu_sound.
    boundary.
  Qed.

  Lemma boundary_neu_conv_r Γ A m n :
    [Γ |- m ~ n : A] ->
    [Γ |- n : A].
  Proof.
    intros ?%conv_neu_sound.
    boundary.
  Qed.

  Lemma boundary_neu_conv_ty Γ A m n :
  [Γ |- m ~ n : A] ->
  [Γ |- A].
  Proof.
    intros ?%conv_neu_sound.
    boundary.
  Qed.

  Lemma conv_neu_ne Γ A m n :
    [Γ |- m ~ n : A] ->
    whne m × whne n.
  Proof.
    induction 1 ; eauto ; split ; econstructor ; now prod_hyp_splitter.
  Qed.

  Definition neuGenData (Γ : context) (T t t' : term) : Type :=
    match t with
      | tRel n => ∑ decl, [× t' = tRel n, [|- Γ], in_ctx Γ n decl & [Γ |- decl ≅ T]]
      | tApp f a => ∑ A B f' a',
          [× t' = tApp f' a', [Γ |- f ~ f' : tProd A B], [Γ |- a ≅ a' : A] & [Γ |- B[a..] ≅ T]]
      | tNatElim P hz hs n => ∑ P' hz' hs' n',
        [× t' = tNatElim P' hz' hs' n',
          [Γ,, tNat |- P ≅ P'], [Γ |- hz ≅ hz' : P[tZero..]], [Γ |- hs ≅ hs' : elimSuccHypTy P],
          [Γ |- n ~ n' : tNat] & [Γ |- P[n..] ≅ T]]
      | tEmptyElim P e => ∑ P' e',
        [× t' = tEmptyElim P' e', [Γ,, tEmpty |- P ≅ P'], [Γ |- e ~ e' : tEmpty] & [Γ |- P[e..] ≅ T]]
      | _ => False
    end.

  Lemma neuConvGen Γ T t t' :
    [Γ |- t ~ t' : T] ->
    neuGenData Γ T t t'.
  Proof.
    induction 1 ; cbn ; repeat esplit ; eauto.
    - econstructor.
      now eapply in_ctx_wf.
    - econstructor.
      eapply typing_subst1.
      1: boundary.
      eapply prod_ty_inv.
      eauto using conv_neu_sound with boundary.
    - econstructor.
      eapply typing_subst1.
      all: eauto using conv_neu_sound with boundary.
    - econstructor.
      eapply typing_subst1.
      all: eauto using conv_neu_sound with boundary.
    - destruct n ; cbn in * ; eauto.
      all: prod_hyp_splitter ; subst.
      all: repeat esplit ; eauto.
      all: now eapply TypeTrans.
  Qed.

  (** Equivalence between the "local" view on neutral injectivity, and the global one. *)

  Lemma neu_inj_conv_neu `{H : !NeutralInj de} : ConvNeutralConv de.
  Proof.
    destruct H as [neu_inj].
    constructor.
    intros * nen nen' Hconv.
    induction nen in T, n', nen', Hconv |- *.
    all: unshelve eapply neu_inj  in Hconv ; tea ; [econstructor|..] ; destruct nen' ; cbn in * ; try easy.
    all: prod_hyp_splitter ; subst.
    all: eapply neuConvConv ; refold ; tea.
    all: econstructor ; eauto.
    now boundary.
  Qed.

  Lemma conv_neu_neu_inj `{H : !ConvNeutralConv de} : NeutralInj de.
  Proof.
    destruct H as [conv_neu_conv].
    constructor.
    intros * Hconv.
    eapply conv_neu_conv in Hconv ; tea.
    eapply neuConvGen in Hconv.
    destruct net ; cbn in Hconv ; prod_hyp_splitter ; subst.
    all: depelim net' ; cbn ; refold.
    all: repeat eexists ; eauto using conv_neu_sound.
  Qed.

  Lemma conv_neu_refl Γ A n :
    whne n ->
    [Γ |- n : A] ->
    [Γ |- n ~ n : A].
  Proof.
    intros wn Hty.
    induction wn in A, Hty |- *.
    all: eapply termGen' in Hty ; cbn in * ; prod_hyp_splitter ; subst.
    all: eapply neuConvConv ; tea.
    all: econstructor ; eauto.
    all: now econstructor.
  Qed.

End NeuConvProperties.

#[export] Hint Resolve boundary_neu_conv_l boundary_neu_conv_r boundary_neu_conv_ty : boundary.
