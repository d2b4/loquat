(** Properties of the declarative neutral conversion of D2-W: stability
    under weakening, soundness, boundaries, generation and reflexivity,
    and the equivalence of injectivity of neutral destructors with
    completeness of neutral conversion, with the cases of projections,
    J and tIdElimComp. The file is over 250 lines and stays whole, as
    one subject.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/NeutralConvProperties.v at commit
    9ca549d, its section NeuConvProperties up to conv_neu_refl.
    As adapted in MLTTSigmaId/TypingProperties/NeutralConv.v, with J's
    last argument compared by conversion; the cases of tIdElimComp are
    written here.

    System: MLTTSigmaId_WeakJ. Layer: syntactic metatheory.
    Dependencies: LibLogRel.Utils, MLTTSigmaId_WeakJ.Syntax.All,
    MLTTSigmaId_WeakJ.GenericAll, MLTTSigmaId_WeakJ.DeclarativeTyping,
    MLTTSigmaId_WeakJ.DeclarativeInstances, MLTTSigmaId_WeakJ.DeclarativeInduction,
    MLTTSigmaId_WeakJ.TypingProperties.DeclarativeProperties,
    MLTTSigmaId_WeakJ.TypingProperties.DeclarativeBoundaries,
    MLTTSigmaId_WeakJ.TypingProperties.PropertiesDefinition,
    MLTTSigmaId_WeakJ.TypingProperties.SubstConsequences,
    MLTTSigmaId_WeakJ.TypingProperties.Stability,
    MLTTSigmaId_WeakJ.TypingProperties.Boundary,
    MLTTSigmaId_WeakJ.TypingProperties.ConvCtx,
    MLTTSigmaId_WeakJ.TypingProperties.TypeInjectivity, Stdlib, Equations.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Equations Require Import Equations.
From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll DeclarativeTyping DeclarativeInstances
  DeclarativeInduction.
From Loquat.MLTTSigmaId_WeakJ.TypingProperties Require Import DeclarativeProperties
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

    - now econstructor.

    - cbn in * ; eapply convne_meta_conv.
      1: now econstructor.
      all: now bsimpl.

    - rewrite <- ! wk_idElim.
      assert [|- Δ ,, A⟨ρ⟩] by (constructor; tea; eapply typing_wk ; boundary).
      cbn in * ; eapply convne_meta_conv.
      1: econstructor ; eauto.
      all: try solve [now eapply typing_wk].
      3: change (tId A⟨ρ⟩ x⟨ρ⟩ y⟨ρ⟩) with (tId A x y)⟨ρ⟩; now eapply typing_wk.
      + rewrite 2!(wk_up_wk1 ρ).
        eapply typing_wk ; eauto.
        change (up_ren ρ) with (wk_up A ρ :> nat -> nat).
        econstructor ; tea ; econstructor.
        * rewrite <- wk_up_wk1, wk_step_wk1; eapply typing_wk ; boundary.
        * rewrite <- 2!wk_up_wk1, 2!wk_step_wk1; now eapply typing_wk ; boundary.
        * rewrite <- wk_up_wk1, wk1_ren_on; cbn; constructor; tea; constructor.
      + eapply convtm_meta_conv.
        1: now eapply typing_wk.
        2: reflexivity.
        now bsimpl.
      + now bsimpl.
      + now bsimpl.

    - rewrite <- 2!wk_idElimComp.
      assert [|- Δ ,, A⟨ρ⟩] by (constructor; tea; eapply typing_wk ; boundary).
      cbn in * ; eapply convne_meta_conv.
      1: econstructor ; eauto.
      all: try solve [now eapply typing_wk].
      + rewrite 2!(wk_up_wk1 ρ).
        eapply typing_wk ; eauto.
        change (up_ren ρ) with (wk_up A ρ :> nat -> nat).
        econstructor ; tea ; econstructor.
        * rewrite <- wk_up_wk1, wk_step_wk1; eapply typing_wk ; boundary.
        * rewrite <- 2!wk_up_wk1, 2!wk_step_wk1; now eapply typing_wk ; boundary.
        * rewrite <- wk_up_wk1, wk1_ren_on; cbn; constructor; tea; constructor.
      + eapply convtm_meta_conv.
        1: now eapply typing_wk.
        2: reflexivity.
        now bsimpl.
      + now bsimpl.
      + now bsimpl.

    - econstructor ; eauto.
      now eapply typing_wk.

  Qed.

  Lemma conv_neu_sound Γ A m n :
    [Γ |- m ~ n : A] ->
    [Γ |- m ≅ n : A].
  Proof.
    induction 1 ; econstructor ; eauto.
    1: now econstructor.
    all: boundary.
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
      | tFst p => ∑ A B p', [× t' = tFst p', [Γ |- p ~ p' : tSig A B] & [Γ |- A ≅ T]]
      | tSnd p => ∑ A B p', [× t' = tSnd p', [Γ |- p ~ p' : tSig A B] & [Γ |- B[(tFst p)..] ≅ T ]]
      | tIdElim A x P hr y e => ∑ A' x' P' hr' y' e',
        [× t' = tIdElim A' x' P' hr' y' e',
          [Γ |- A ≅ A'], [Γ |- x ≅ x' : A], [Γ,, A,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P ≅ P'],
          [Γ |- hr ≅ hr' : P[tRefl A x .: x..]], [Γ |- y ≅ y' : A], [Γ |- e ≅ e' : tId A x y]
          & [Γ |- P[e .: y..] ≅ T]]
      | tIdElimComp A x P hr => ∑ A' x' P' hr',
        [× t' = tIdElimComp A' x' P' hr',
          [Γ |- A ≅ A'], [Γ |- x ≅ x' : A], [Γ,, A,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P ≅ P'],
          [Γ |- hr ≅ hr' : P[tRefl A x .: x..]]
          & [Γ |- tId P[tRefl A x .: x..] (tIdElim A x P hr x (tRefl A x)) hr ≅ T]]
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
    - econstructor.
      eapply sig_ty_inv.
      eauto using conv_neu_sound with boundary.
    - econstructor.
      eapply typing_subst1.
      1: econstructor.
      2: eapply sig_ty_inv.
      all: eauto using conv_neu_sound with boundary.
    - econstructor.
      eapply typing_subst2 ; last first.
      + boundary.
      + cbn.
        eapply typing_meta_conv.
        1: eauto using conv_neu_sound with boundary.
        now bsimpl.
      + boundary.
      + boundary.
    - eapply TypeRefl.
      eapply (boundary_tm _ _ (tIdElimComp A x P hr)).
      econstructor.
      all: boundary.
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
