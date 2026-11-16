(** Functionality of the declarative judgments in convertible
    substitutions, for the Prop-valued logical relations of D3 and D5,
    generic over the terms and over the relation: convertible
    substitutions into a well-formed context are related by every
    validity relation of their codomain (VCtx_ConvSubst_prop), and a
    type, a term or a conversion under two convertible substitutions,
    or under the substitution of two convertible terms for the last
    variable, gives a conversion (typing_subst_conv_prop,
    typing_subst1_conv_prop). The fundamental lemma, at the judgments
    whose substitutions it concerns, and the escape of the relation are
    hypotheses, so the conversions come out as [inhabited] statements.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), at commit 9ca549d:
    VCtx_ConvSubst_prop from Fundamental_subst_conv in
    theories/Fundamental.v, rewritten for ValidityProp's validity after
    McTT; typing_subst_conv_prop from _typing_subst in
    theories/TypingProperties/Substitution.v; and typing_subst1_conv_prop
    from typing_subst1 in theories/TypingProperties/SubstConsequences.v.
    Moved here from D3's TypingProperties/SubstitutionConv.v and its
    copy in MLTTTarget, with the terms and the relation made parameters,
    and the reflexivity of the identity substitution a hypothesis.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils JudgmentNotations GenericJudgments
  GenericProperties ValidityProp FundamentalDefProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws.
Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Section FundamentalSubstProp.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {SLaws : SubstitutionLaws term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta}
    `{!RedType term ta} `{!RedTerm term ta}
    `{!WfContextProperties (term := term) (ta := ta)}.

  Variable RedTyEq : nat -> list term -> term -> term -> Prop.
  Variable RedTmEq : nat -> list term -> term -> term -> term -> term -> Prop.

  (** The relation's laws, its escape and the validity of a term at the
      identity substitution. *)
  Hypothesis tm_level : forall {l l' Γ t u A},
    RedTmEq l Γ t u A A -> RedTyEq l' Γ A A -> RedTmEq l' Γ t u A A.
  Hypothesis ty_refl_l : forall {l Γ A B}, RedTyEq l Γ A B -> RedTyEq l Γ A A.
  Hypothesis esc_ty : forall {l Γ A B},
    RedTyEq l Γ A B -> inhabited (TypeConvWf Γ A B).
  Hypothesis esc_tm : forall {l Γ t u A},
    RedTmEq l Γ t u A A -> inhabited (TermConvWf Γ A t u).
  Hypothesis vtm_red : forall {l Γ t u A},
    VTmEq RedTyEq RedTmEq l Γ t u A -> RedTmEq l Γ t u A A.

  (** The fundamental lemma at types, terms and their conversions. *)
  Hypothesis fund_ty : forall Γ A, [Γ |- A] -> FundTyProp RedTyEq RedTmEq Γ A.
  Hypothesis fund_tm : forall Γ A t,
    [Γ |- t : A] -> FundTmProp RedTyEq RedTmEq Γ A t.
  Hypothesis fund_tyeq : forall Γ A B,
    [Γ |- A ≅ B] -> FundTyEqProp RedTyEq RedTmEq Γ A B.
  Hypothesis fund_tmeq : forall Γ A t u,
    [Γ |- t ≅ u : A] -> FundTmEqProp RedTyEq RedTmEq Γ A t u.

  Local Notation VCtx := (VCtx RedTyEq RedTmEq).

  (** Convertible substitutions into a well-formed context are related
      by every validity relation of their codomain. *)
  Lemma VCtx_ConvSubst_prop {Γ S Δ σ σ'} :
    VCtx Γ S -> [|- Δ] -> [Δ |-s σ ≅ σ' : Γ] -> S Δ σ σ'.
  Proof.
    intros hΓ hΔ hσ; induction hσ as [σ σ'|σ σ' Γ A hσ ih hσ0] in S, hΓ |- *.
    - inversion hΓ as [S0 hS|]; subst.
      apply hS; constructor; exact hΔ.
    - inversion hΓ as [|Γ' A' l S0 S1 hS0 hA hS1]; subst.
      apply hS1; split; [now apply ih|].
      destruct (fund_tmeq _ _ _ _ hσ0) as [l' hv].
      eapply tm_level; [exact (vtm_red hv)|].
      eapply ty_refl_l, (hA _ _ (↑ >> σ')), ih; exact hS0.
  Qed.

  (** Types, terms and conversions under convertible substitutions. *)
  Theorem typing_subst_conv_prop {Γ Δ σ σ'} :
    [|- Δ] -> [Δ |-s σ ≅ σ' : Γ] ->
    (forall A, [Γ |- A] -> inhabited ([Δ |- A[σ] ≅ A[σ']])) ×
    (forall A t, [Γ |- t : A] -> inhabited ([Δ |- t[σ] ≅ t[σ'] : A[σ]])) ×
    (forall A B, [Γ |- A ≅ B] -> inhabited ([Δ |- A[σ] ≅ B[σ']])) ×
    (forall A t u, [Γ |- t ≅ u : A] ->
      inhabited ([Δ |- t[σ] ≅ u[σ'] : A[σ]])).
  Proof.
    intros hΔ hσ; refine (_, _, _, _); intros * h.
    - destruct (fund_ty _ _ h) as [l [S [hS hA]]].
      destruct (esc_ty (hA _ _ _ (VCtx_ConvSubst_prop hS hΔ hσ))) as [[]].
      now constructor.
    - destruct (fund_tm _ _ _ h) as [l [S [hS ht]]].
      destruct (esc_tm (proj2 (ht _ _ _ (VCtx_ConvSubst_prop hS hΔ hσ)))) as [[]].
      now constructor.
    - destruct (fund_tyeq _ _ _ h) as [l [S [hS hA]]].
      destruct (esc_ty (hA _ _ _ (VCtx_ConvSubst_prop hS hΔ hσ))) as [[]].
      now constructor.
    - destruct (fund_tmeq _ _ _ _ h) as [l [S [hS ht]]].
      destruct (esc_tm (proj2 (ht _ _ _ (VCtx_ConvSubst_prop hS hΔ hσ)))) as [[]].
      now constructor.
  Qed.

  (** Substitution of convertible terms for the last variable, given the
      reflexivity of the identity substitution. *)
  Corollary typing_subst1_conv_prop
    (id_refl : forall Γ, [|- Γ] -> [Γ |-s ids ≅ ids : Γ]) Γ T t t' :
    [Γ |- t ≅ t' : T] ->
    (forall A, [Γ,, T |- A] -> inhabited ([Γ |- A[t..] ≅ A[t'..]])) ×
    (forall A u, [Γ,, T |- u : A] ->
      inhabited ([Γ |- u[t..] ≅ u[t'..] : A[t..]])) ×
    (forall A B, [Γ,, T |- A ≅ B] -> inhabited ([Γ |- A[t..] ≅ B[t'..]])) ×
    (forall A u v, [Γ,, T |- u ≅ v : A] ->
      inhabited ([Γ |- u[t..] ≅ v[t'..] : A[t..]])).
  Proof.
    intros Ht.
    pose proof (wfc_convtm Ht) as wfΓ.
    apply typing_subst_conv_prop; [exact wfΓ|constructor].
    - exact (id_refl _ wfΓ).
    - cbn; eapply convtm_meta_conv; [exact Ht| |reflexivity].
      rewrite (subst_ext _ ids); [apply subst_ids|now intros n].
  Qed.
End FundamentalSubstProp.
