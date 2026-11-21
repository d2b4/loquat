(** Boundary lemmas for the declarative judgments of D5-Ind, the
    well-formedness of the context of each judgment, and the properties
    of typed reduction: its weakening, its congruences at application
    and decoding, and its transitivity. D5's
    (MLTTTarget/TypingProperties/DeclarativeBoundaries.v), over a
    signature; the weakening of typed reduction takes the signature's
    declarations scoped, as D5-Ind's typing_wk does. Its consequences
    that name no type former are LibLogRel's RedClosureProps, which this
    file re-exports at the system's instance of RedClosureLaws.

    Source: Adapted from D5's DeclarativeBoundaries.v, itself adapted
    from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard, Pédrot and
    Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/DeclarativeProperties.v at commit 9ca549d.

    System: MLTTTarget_Ind. Layer: syntactic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTTarget_Ind.Syntax Require Import All.
From Loquat.MLTTTarget_Ind Require Import DeclarativeTyping DeclarativeInstances.
From Loquat.MLTTTarget_Ind.TypingProperties Require Import WeakeningCasesFamily
  DeclarativeProperties.
From Loquat.LibLogRel Require Export RedClosureProps.

Import DeclarativeTypingData.

(** ** A first set of boundary conditions *)

(** These lemmas assert that various boundary conditions, ie that if a certain typing-like relation
holds, some of its components are themselves well-formed. For instance, if [Γ |- t ⤳* u : A] then
[Γ |- t : A ]. The tactic boundary automates usage of these lemmas. *)

(** We cannot prove yet that all boundaries are well-typed: this needs stability of typing
by substitution and injectivity of type constructors, which we get from the logical relation.*)

Section Boundaries.
  Import DeclarativeTypingData.
  Context {Σ : Signature}.

  Definition boundary_ctx_ctx {Γ A} : [|- Γ,, A] -> [|- Γ].
  Proof.
    now inversion 1.
  Qed.

  Definition boundary_ctx_tip {Γ A} : [|- Γ,, A] -> [Γ |- A].
  Proof.
    now inversion 1.
  Qed.

  Definition boundary_tm_ctx {Γ} {t A} :
      [ Γ |- t : A ] ->
      [ |- Γ ].
  Proof.
    induction 1 ; now eauto using boundary_ctx_ctx.
  Qed.

  Definition boundary_ty_ctx {Γ} {A} :
      [ Γ |- A ] ->
      [ |- Γ ].
  Proof.
    induction 1; now eauto using boundary_tm_ctx.
  Qed.

  Definition boundary_tm_conv_ctx {Γ} {t u A} :
      [ Γ |- t ≅ u : A ] ->
      [ |- Γ ].
  Proof.
      induction 1 ; now eauto using boundary_tm_ctx, boundary_ty_ctx.
  Qed.

  Definition boundary_ty_conv_ctx {Γ} {A B} :
      [ Γ |- A ≅ B ] ->
      [ |- Γ ].
  Proof.
    induction 1 ; try now eauto using boundary_ty_ctx, boundary_tm_conv_ctx.
    all: match goal with H : TypingDecl _ _ _ |- _ => exact (boundary_tm_ctx H) end.
  Qed.


  Definition boundary_red_l {Γ t u K} :
    [ Γ |- t ⤳* u ∈ K] ->
    match K with istype => [ Γ |- t ] | isterm A => [ Γ |- t : A ] end.
  Proof.
    destruct 1; assumption.
  Qed.

  Definition boundary_red_tm_l {Γ t u A} :
    [ Γ |- t ⤳* u : A] ->
    [ Γ |- t : A ].
  Proof.
    apply @boundary_red_l with (K := isterm A).
  Qed.

  Definition boundary_red_ty_l {Γ A B} :
    [ Γ |- A ⤳* B ] ->
    [ Γ |- A ].
  Proof.
    apply @boundary_red_l with (K := istype).
  Qed.

End Boundaries.

#[export] Hint Resolve
  boundary_ctx_ctx boundary_ctx_tip boundary_tm_ctx
  boundary_ty_ctx boundary_tm_conv_ctx boundary_ty_conv_ctx
  boundary_red_tm_l
  boundary_red_ty_l : boundary.


(** ** Typed reduction *)

(** Its consequences that name no type former, from untyped reduction
    to transitivity, are LibLogRel's RedClosureProps, which this file
    re-exports, at the rules of this instance. *)

#[export] Instance RedClosureLaws_de {Σ : Signature} : RedClosureLaws (ta := de) (red := RedClosureAlg) := {|
  rcl_ty_conv _ _ _ _ := wfTermConv ;
  rcl_convtm_conv _ _ _ _ _ := TermConv ;
  rcl_convty_trans _ _ _ _ := TypeTrans ;
  rcl_convtm_trans _ _ _ _ _ := TermTrans ;
  rcl_red_trans _ _ _ := PreOrder_Transitive (R := RedClosureAlg) _ _ _ |}.

(** ** Weakenings of reduction *)

Section RedWk.
  Context {Σ : Signature} {HΣ : SignatureScoped}.

Lemma redtmdecl_wk {Γ Δ t u A} (ρ : Δ ≤ Γ) :
  [|- Δ ] -> [Γ |- t ⤳* u : A] -> [Δ |- t⟨ρ⟩ ⤳* u⟨ρ⟩ : A⟨ρ⟩].
Proof.
  intros * ? []; split.
  - now apply typing_wk.
  - now apply credalg_wk.
  - now apply typing_wk.
Qed.

Lemma redtydecl_wk {Γ Δ A B} (ρ : Δ ≤ Γ) :
  [|- Δ ] -> [Γ |- A ⤳* B] -> [Δ |- A⟨ρ⟩ ⤳* B⟨ρ⟩].
Proof.
  intros * ? []; split.
  - now apply typing_wk.
  - now apply credalg_wk.
  - now apply typing_wk.
Qed.

End RedWk.

(** ** Derived rules for multi-step reduction *)

Section RedDerived.
  Context {Σ : Signature}.

Lemma redtmdecl_app Γ A B f f' t :
  [ Γ |- f ⤳* f' : tProd A B ] ->
  [ Γ |- t : A ] ->
  [ Γ |- tApp f t ⤳* tApp f' t : B[t..] ].
Proof.
  intros [] ?; split.
  + now econstructor.
  + now apply redalg_app.
  + econstructor; [tea|now apply TermRefl].
Qed.

Lemma redtydecl_el Γ l a a' :
  [ Γ |- a ⤳* a' : U l] -> [Γ |- tEl a ⤳* tEl a' ].
Proof.
  intros []; split.
  + now econstructor.
  + now apply redalg_el.
  + now econstructor.
Qed.

End RedDerived.

#[export] Instance RedTermTrans {Σ : Signature} (Γ : context) A : Transitive (red_tm Γ A) :=
  redtmdecl_trans Γ A.

#[export] Instance RedTypeTrans {Σ : Signature} (Γ : context) : Transitive (red_ty Γ) :=
  redtydecl_trans Γ.
