(** Stability of the declarative judgments of D5 under context
    conversion, without premises on the contexts: convertible contexts
    are well-formed, context conversion is symmetric and transitive,
    the variables of convertible contexts have convertible types, the
    contexts of J's motive at convertible arguments are convertible,
    and generation up to conversion. D5's boundary lemmas are
    [inhabited] statements, so these are too.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), at commit 9ca549d:
    file theories/TypingProperties/Stability.v, its sections ConvCtx and
    TypingStronger, and _idElimMotiveCtxConv of
    theories/TypingProperties/Boundary.v, as adapted for D2 in
    MLTTSigmaId.TypingProperties.ConvCtx. conv_ctx_wf is written here:
    LogRel-Coq reads it off its boundary lemmas.

    The file is D3's MLTTUniverses.TypingProperties.ConvCtx,
    unchanged but for its imports, which give D5's judgments.

    System: MLTTTarget. Layer: syntactic metatheory.
    Dependencies: LibLogRel.Utils, MLTTTarget.Syntax.All,
    MLTTTarget.GenericAll, MLTTTarget.DeclarativeTyping,
    MLTTTarget.DeclarativeInstances,
    MLTTTarget.DeclarativeInduction,
    MLTTTarget.TypingProperties.DeclarativeProperties,
    MLTTTarget.TypingProperties.DeclarativeBoundaries,
    MLTTTarget.TypingProperties.WeakDeclarativeInstance,
    MLTTTarget.TypingProperties.Boundary,
    MLTTTarget.TypingProperties.Stability, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll DeclarativeTyping
  DeclarativeInstances DeclarativeInduction.
From Loquat.MLTTTarget.TypingProperties Require Import DeclarativeProperties
  DeclarativeBoundaries WeakDeclarativeInstance Boundary Stability.

Import DeclarativeTypingData WeakDeclarativeTypingProperties.

(** ** Convertible contexts *)

Lemma conv_ctx_wf {Γ Δ} :
  [|- Γ ≅ Δ] -> inhabited ([|- Γ] × [|- Δ]).
Proof.
  induction 1 as [|Γ A Δ B HΓΔ [[wfΓ wfΔ]] HAB].
  1: now repeat constructor.
  destruct (boundary_ty_conv HAB) as [[hA hB]].
  constructor; split; constructor; tea.
  eapply _stability; tea.
  now eapply _convCtxSym.
Qed.

Section ConvCtx.

  Let PCon (Γ : context) := True.
  Let PTy (Γ : context) (A : term) := forall Δ,
    [|- Δ ≅ Γ] -> inhabited ([Δ |- A]).
  Let PTm (Γ : context) (A t : term) := forall Δ,
    [|- Δ ≅ Γ] -> inhabited ([Δ |- t : A]).
  Let PTyEq (Γ : context) (A B : term) := forall Δ,
    [|- Δ ≅ Γ] -> inhabited ([Δ |- A ≅ B]).
  Let PTmEq (Γ : context) (A t u : term) := forall Δ,
    [|- Δ ≅ Γ] -> inhabited ([Δ |- t ≅ u : A]).

  Theorem stability : WfDeclInductionConcl PCon PTy PTm PTyEq PTmEq.
  Proof.
    red; prod_splitter; intros; red; intros.
    1: easy.
    all: destruct (conv_ctx_wf H) as [[]]; constructor.
    all: eapply _stability; tea.
  Qed.

End ConvCtx.

Lemma conv_ctx_sym {Γ Δ} :
  [|- Γ ≅ Δ] -> inhabited ([|- Δ ≅ Γ]).
Proof.
  intros H; destruct (conv_ctx_wf H) as [[]].
  constructor; now eapply _convCtxSym.
Qed.

Lemma conv_ctx_trans {Γ1 Γ2 Γ3} :
  [|- Γ1 ≅ Γ2] -> [|- Γ2 ≅ Γ3] -> inhabited ([|- Γ1 ≅ Γ3]).
Proof.
  intros H1 H2.
  induction H1 in Γ3, H2 |- *.
  all: inversion H2 ; subst ; clear H2.
  1: now repeat constructor.
  destruct (IHConvCtx _ H3) as [h].
  destruct (stability) as (_ & _ & _ & hst & _).
  destruct (hst _ _ _ H5 _ H1) as [h'].
  constructor; constructor; tea.
  now etransitivity.
Qed.

(** ** Variables of convertible contexts *)

Lemma in_ctx_conv_r Γ' Γ n decl :
  [|-[de] Γ' ≅ Γ] ->
  in_ctx Γ n decl ->
  inhabited (∑ decl', (in_ctx Γ' n decl') × ([Γ' |-[de] decl' ≅ decl])).
Proof.
  intros Hconv Hin.
  induction Hin in Γ', Hconv |- *.
  all: inversion Hconv as [|Γ'' A'' ? ? HΓ HA]; subst; clear Hconv.
  all: destruct (conv_ctx_wf HΓ) as [[wfΓ' _]].
  all: destruct (boundary_ty_conv_l HA) as [hA].
  1: constructor; eexists ; split.
  - now econstructor.
  - cbn.
    renToWk.
    eapply typing_wk ; tea.
    now econstructor.
  - destruct (IHHin _ HΓ) as [[d'' [??]]].
    constructor; econstructor ; split.
    1: now econstructor.
    cbn.
    renToWk.
    eapply typing_wk ; tea.
    now econstructor.
Qed.

Lemma in_ctx_conv_l Γ' Γ n decl' :
  [|-[de] Γ' ≅ Γ] ->
  in_ctx Γ' n decl' ->
  inhabited (∑ decl, (in_ctx Γ n decl) × ([Γ' |-[de] decl' ≅ decl])).
Proof.
  intros Hconv Hin.
  destruct (conv_ctx_sym Hconv) as [Hconv'].
  destruct (in_ctx_conv_r _ _ _ _ Hconv' Hin) as [[decl [Hin' Hd]]].
  destruct (stability) as (_ & _ & _ & hst & _).
  destruct (hst _ _ _ Hd _ Hconv) as [Hd'].
  constructor; eexists ; split ; tea.
  now symmetry.
Qed.

(** ** Changing the last type of a context *)

Theorem stability1 (Γ : context) A A' :
  [Γ |- A ≅ A'] ->
  (forall (T : term), [Γ,, A' |-[de] T] -> inhabited ([Γ,, A |-[de] T]))
  × (forall (T t : term), [Γ,, A' |-[ de ] t : T] -> inhabited ([Γ,, A |-[de] t : T]))
  × (forall (T T' : term), [Γ,, A' |-[ de ] T ≅ T'] -> inhabited ([Γ,, A |-[de] T ≅ T']))
  × (forall (T t u : term),
        [Γ,, A' |-[ de ] t ≅ u : T] -> inhabited ([Γ,, A |-[de] t ≅ u : T])).
Proof.
  intros HA.
  refine (_, _, _, _); intros.
  all: destruct (boundary_ty_conv_l HA) as [hA]; constructor.
  all: now eapply (_stability1 _ _ _ hA HA).
Qed.

(** The contexts of J's motive at convertible arguments. *)
Lemma idElimMotiveCtxConv {Γ Γ' A A' x x'} :
  [|- Γ ≅ Γ'] ->
  [Γ |- A ≅ A'] ->
  [Γ |- x ≅ x' : A] ->
  inhabited ([ |- (Γ',, A'),, tId A'⟨@wk1 Γ' A'⟩ x'⟨@wk1 Γ' A'⟩ (tRel 0) ≅
    (Γ,, A),, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)]).
Proof.
  intros HΓ HA Hx.
  destruct (conv_ctx_wf HΓ) as [[wfΓ _]].
  destruct (boundary_ty_conv_l HA) as [hA].
  assert [|- Γ,, A] by now constructor.
  eapply conv_ctx_sym.
  constructor.
  1: now constructor.
  erewrite (wk1_irr (t:=A')), (wk1_irr (t:=x')) ; econstructor.
  1,2: eapply typing_wk; tea.
  rewrite wk1_ren_on; eapply TermRefl; now eapply ty_var0.
Qed.

(** ** Generation up to conversion *)

Lemma termGen' Γ t A :
  [Γ |- t : A] ->
  inhabited (∑ A', (termGenData Γ t A') × [Γ |- A' ≅ A]).
Proof.
  intros * H.
  destruct (_termGen _ _ _ H) as [? [? [->|]]].
  2: now constructor; eexists.
  destruct (boundary_tm H) as [hA].
  constructor; eexists ; split ; tea.
  now econstructor.
Qed.

Lemma typing_eta' (Γ : context) A B f :
  [Γ |- f : tProd A B] ->
  inhabited ([Γ,, A |- eta_expand f : B]).
Proof.
  intros Hf.
  destruct (boundary_tm Hf) as [[hA hB]%prod_ty_inv].
  constructor; now eapply typing_eta.
Qed.
