(** Functionality of the declarative judgments of D5 in convertible
    substitutions: a type, a term or a conversion under two convertible
    substitutions gives a conversion. D5's logical relation is in
    [Prop], so the conversions come out as [inhabited] statements.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), at commit 9ca549d:
    VCtx_ConvSubst from Fundamental_subst_conv in theories/Fundamental.v,
    rewritten for D3's validity after McTT; typing_subst_conv from
    _typing_subst in theories/TypingProperties/Substitution.v; and
    subst_refl and typing_subst1_conv from subst_refl and typing_subst1
    in theories/TypingProperties/SubstConsequences.v.

    The file is D3's MLTTUniverses.TypingProperties.SubstitutionConv, unchanged
    but for its imports, which give D5's terms and judgments.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.DeclarativeTyping, MLTTTarget.DeclarativeInstances,
    MLTTTarget.TypingProperties.DeclarativeProperties,
    MLTTTarget.TypingProperties.DeclarativeBoundaries,
    MLTTTarget.TypingProperties.WeakDeclarativeInstance,
    MLTTTarget.TypingProperties.SubstitutionBasics,
    MLTTTarget.LogicalRelation.Escape,
    MLTTTarget.LogicalRelation.Irrelevance,
    MLTTTarget.LogicalRelation.Conversion,
    MLTTTarget.Validity.Validity, MLTTTarget.Validity.Escape,
    MLTTTarget.Fundamental.Definitions,
    MLTTTarget.Fundamental.Fundamental, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll DeclarativeTyping
  DeclarativeInstances.
From Loquat.MLTTTarget.TypingProperties Require Import DeclarativeProperties
  DeclarativeBoundaries WeakDeclarativeInstance SubstitutionBasics.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape Irrelevance
  Conversion.
From Loquat.MLTTTarget.Validity Require Import Validity Escape.
From Loquat.MLTTTarget.Fundamental Require Import Definitions Fundamental.

Import DeclarativeTypingData WeakDeclarativeTypingProperties
  WeakDeclarativeTypingData.

(** A well-typed substitution is convertible to itself. *)
Lemma subst_refl {Γ Δ σ} : [Γ |-s σ : Δ] -> [Γ |-s σ ≅ σ : Δ].
Proof.
  induction 1; econstructor; tea.
  now eapply TermRefl.
Qed.

(** Convertible substitutions into a well-formed context are related by
    every validity relation of their codomain. *)
Lemma VCtx_ConvSubst {Γ S Δ σ σ'} :
  VCtx Γ S -> [|- Δ] -> [Δ |-s σ ≅ σ' : Γ] -> S Δ σ σ'.
Proof.
  intros hΓ hΔ hσ; induction hσ as [σ σ'|σ σ' Γ A hσ ih hσ0] in S, hΓ |- *.
  - inversion hΓ as [S0 hS|]; subst.
    apply hS; constructor; exact hΔ.
  - inversion hΓ as [|Γ' A' l S0 S1 hS0 hA hS1]; subst.
    apply hS1; split; [now apply ih|].
    destruct (Fundamental (H := DeclarativeTypingProperties)) as (_ & _ & _ & _ & hfund).
    destruct (hfund _ _ _ _ hσ0) as [l' hv].
    eapply RedTmEq_level; [exact (VTmEq_RedTmEq hv)|].
    eapply RedTyEq_refl_l, (hA _ _ (↑ >> σ')), ih; exact hS0.
Qed.

(** Types, terms and conversions under convertible substitutions. *)
Theorem typing_subst_conv {Γ Δ σ σ'} :
  [|- Δ] -> [Δ |-s σ ≅ σ' : Γ] ->
  (forall A, [Γ |- A] -> inhabited ([Δ |- A[σ] ≅ A[σ']])) ×
  (forall A t, [Γ |- t : A] -> inhabited ([Δ |- t[σ] ≅ t[σ'] : A[σ]])) ×
  (forall A B, [Γ |- A ≅ B] -> inhabited ([Δ |- A[σ] ≅ B[σ']])) ×
  (forall A t u, [Γ |- t ≅ u : A] ->
    inhabited ([Δ |- t[σ] ≅ u[σ'] : A[σ]])).
Proof.
  intros hΔ hσ.
  destruct (Fundamental (H := DeclarativeTypingProperties)) as (_ & hty & htm & htyeq & htmeq).
  refine (_, _, _, _); intros * h.
  - destruct (hty _ _ h) as [l [S [hS hA]]].
    destruct (escape_RedTyEq (hA _ _ _ (VCtx_ConvSubst hS hΔ hσ))) as [[]].
    now constructor.
  - destruct (htm _ _ _ h) as [l [S [hS ht]]].
    destruct (escape_RedTmEq (proj2 (ht _ _ _ (VCtx_ConvSubst hS hΔ hσ)))) as [[]].
    now constructor.
  - destruct (htyeq _ _ _ h) as [l [S [hS hA]]].
    destruct (escape_RedTyEq (hA _ _ _ (VCtx_ConvSubst hS hΔ hσ))) as [[]].
    now constructor.
  - destruct (htmeq _ _ _ _ h) as [l [S [hS ht]]].
    destruct (escape_RedTmEq (proj2 (ht _ _ _ (VCtx_ConvSubst hS hΔ hσ)))) as [[]].
    now constructor.
Qed.

(** Substitution of convertible terms for the last variable. *)
Corollary typing_subst1_conv Γ T t t' : [Γ |- t ≅ t' : T] ->
  (forall A, [Γ,, T |- A] -> inhabited ([Γ |- A[t..] ≅ A[t'..]])) ×
  (forall A u, [Γ,, T |- u : A] -> inhabited ([Γ |- u[t..] ≅ u[t'..] : A[t..]])) ×
  (forall A B, [Γ,, T |- A ≅ B] -> inhabited ([Γ |- A[t..] ≅ B[t'..]])) ×
  (forall A u v, [Γ,, T |- u ≅ v : A] ->
    inhabited ([Γ |- u[t..] ≅ v[t'..] : A[t..]])).
Proof.
  intros Ht.
  assert [|- Γ] by now eapply boundary_tm_conv_ctx.
  assert [Γ |-s t.. ≅ t'.. : Γ,, T].
  { econstructor.
    - asimpl; now eapply subst_refl, id_subst.
    - cbn; now asimpl. }
  now eapply typing_subst_conv.
Qed.
