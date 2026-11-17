(** Stability of the declarative judgments of D2-W under
    context conversion, which is an equivalence, conversion of the
    variables of convertible contexts, conversion of the context of
    J's motive, and generation up to conversion.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/SubstConsequences.v at commit 9ca549d, its
    sections ConvCtx and TypingStronger.

    The proofs of ConvCtxTrans, in_ctx_conv_r and in_ctx_conv_l are
    LibLogRel's SubstStability's, generic over the terms, used
    directly.

    System: MLTTSigmaId_WeakJ. Layer: syntactic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll DeclarativeInduction.
From Loquat.MLTTSigmaId_WeakJ.TypingProperties Require Import DeclarativeProperties
  DeclarativeBoundaries WeakDeclarativeInstance PropertiesDefinition
  SubstConsequences Boundary.
From Loquat.LibLogRel Require SubstStability.

Set Printing Primitive Projection Parameters.

Import WeakDeclarativeTypingProperties.

Section ConvCtx.

  Context `{!TypingSubst de}.

  Let PCon (Γ : context) := True.
  Let PTy (Γ : context) (A : term) := forall Δ,
    [|- Δ ≅ Γ] -> [Δ |- A].
  Let PTm (Γ : context) (A t : term) := forall Δ,
    [|- Δ ≅ Γ] -> [Δ |- t : A].
  Let PTyEq (Γ : context) (A B : term) := forall Δ,
    [|- Δ ≅ Γ] -> [Δ |- A ≅ B].
  Let PTmEq (Γ : context) (A t u : term) := forall Δ,
    [|- Δ ≅ Γ] -> [Δ |- t ≅ u : A].

  Theorem stability : WfDeclInductionConcl PCon PTy PTm PTyEq PTmEq.
  Proof.
    red; prod_splitter; intros; red; intros;
      [exact I|eapply SubstStability.stability_ty|eapply SubstStability.stability_tm
      |eapply SubstStability.stability_tyeq|eapply SubstStability.stability_tmeq]; tea; boundary.
  Qed.


  #[global] Instance ConvCtxSym : Symmetric ConvCtx.
  Proof.
    intros Γ Δ.
    induction 1.
    all: constructor ; tea.
    eapply stability ; tea.
    now symmetry.
  Qed.

  Corollary conv_ctx_refl_r (Γ Δ : context) :
    [ |- Γ ≅ Δ] ->
    [|- Δ ≅ Δ].
  Proof.
    intros H.
    symmetry in H.
    now eapply SubstStability.ctx_refl ; boundary.
  Qed.

  #[global] Instance ConvCtxTrans : Transitive ConvCtx.
  Proof.
    intros Γ1 Γ2 Γ3 H1 H2; apply (SubstStability.conv_ctx_trans (Γ2 := Γ2)); [boundary|exact H1|exact H2].
  Qed.


Lemma in_ctx_conv_r Γ' Γ n decl :
  [|-[de] Γ' ≅ Γ] ->
  in_ctx Γ n decl ->
  ∑ decl', (in_ctx Γ' n decl') × ([Γ' |-[de] decl' ≅ decl]).
Proof.
  intros Hconv Hin; apply (SubstStability.in_ctx_conv_r (Γ := Γ)); [boundary|exact Hconv|exact Hin].
Qed.

Lemma in_ctx_conv_l Γ' Γ n decl' :
  [|-[de] Γ' ≅ Γ] ->
  in_ctx Γ' n decl' ->
  ∑ decl, (in_ctx Γ n decl) × ([Γ' |-[de] decl' ≅ decl]).
Proof.
  intros Hconv Hin; apply (SubstStability.in_ctx_conv_l (Γ := Γ)); [boundary|now eapply boundary_ctx_conv_l; symmetry|exact Hconv|exact Hin].
Qed.

End ConvCtx.

Section TypingStronger.
  Context `{!TypingSubst de}.

  Theorem stability1 (Γ : context) A A' :
    [Γ |- A ≅ A'] ->
    (forall (T : term), [Γ,, A' |-[de] T] -> [Γ,, A |-[de] T])
    × (forall (T t : term), [Γ,, A' |-[ de ] t : T] -> [Γ,, A |-[de] t : T])
    × (forall (T T' : term), [Γ,, A' |-[ de ] T ≅ T'] -> [Γ,, A |-[de] T ≅ T'])
    × (forall (T t u : term),
          [Γ,, A' |-[ de ] t ≅ u : T] -> [Γ,, A |-[de] t ≅ u : T]).
  Proof.
    intros.
    apply SubstStability.stability1 ; tea.
    all: boundary.
  Qed.

  Lemma idElimMotiveCtxConv {Γ Γ' A A' x x'} :
    [|- Γ ≅ Γ'] ->
    [Γ |- A ≅ A'] ->
    [Γ |- x ≅ x' : A] ->
    [ |- (Γ',, A'),, tId A'⟨@wk1 Γ' A'⟩ x'⟨@wk1 Γ' A'⟩ (tRel 0) ≅ (Γ,, A),, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)].
  Proof.
    intros.
    assert [|- Γ] by boundary.
    assert [Γ |- A] by boundary.
    assert [Γ' |- A'].
    {
    eapply stability.
    2: now symmetry.
    now boundary.
    }
    apply _idElimMotiveCtxConv ; eauto.
    - constructor.
      1: constructor ; boundary.
      constructor.
      + eapply typing_wk.
        2: constructor.
        all: boundary.
      + eapply typing_wk.
        2: constructor.
        all: boundary.
      + rewrite wk1_ren_on.
        do 2 constructor.
        all: boundary.
    - constructor.
      1: econstructor ; boundary.
      constructor.
      + eapply typing_wk.
        2: constructor.
        all: boundary.
      + eapply typing_wk.
        2: econstructor ; boundary.
        eapply stability.
        2: now symmetry.
        econstructor ; tea.
        boundary.
      + rewrite wk1_ren_on.
        do 2 constructor.
        all: boundary.
  Qed.

  Lemma termGen' Γ t A :
    [Γ |- t : A] ->
    ∑ A', (termGenData Γ t A') × [Γ |- A' ≅ A].
  Proof.
    intros * H.
    destruct (_termGen _ _ _ H) as [? [? [->|]]].
    2: now eexists.
    eexists ; split ; tea.
    econstructor.
    boundary.
  Qed.

  Lemma typing_eta' (Γ : context) A B f :
    [Γ |- f : tProd A B] ->
    [Γ,, A |- eta_expand f : B].
  Proof.
    intros Hf.
    eapply typing_eta ; tea.
    - eapply prod_ty_inv.
      boundary.
    - eapply prod_ty_inv.
      boundary.
  Qed.

End TypingStronger.