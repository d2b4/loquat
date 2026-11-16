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

    subst_refl is an instance of LibLogRel's SubstBasics, and
    typing_subst_conv and typing_subst1_conv of LibLogRel's
    FundamentalSubstProp, where their proofs and VCtx_ConvSubst are,
    generic over the terms and the relation.

    The file is D3's MLTTUniverses.TypingProperties.SubstitutionConv, unchanged
    but for its imports, which give D5's terms and judgments.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll DeclarativeTyping
  DeclarativeInstances.
From Loquat.MLTTTarget.TypingProperties Require Import
  WeakDeclarativeInstance SubstitutionBasics.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape Irrelevance
  Conversion.
From Loquat.MLTTTarget.Validity Require Import Escape.
From Loquat.MLTTTarget.Fundamental Require Import Fundamental.
From Loquat.LibLogRel Require SubstBasics FundamentalSubstProp.

Import DeclarativeTypingData WeakDeclarativeTypingProperties
  WeakDeclarativeTypingData.

(** A well-typed substitution is convertible to itself. *)
Lemma subst_refl {Γ Δ σ} : [Γ |-s σ : Δ] -> [Γ |-s σ ≅ σ : Δ].
Proof. exact (SubstBasics.subst_refl (fun _ _ _ h => TermRefl h)). Qed.

(** The library's hypotheses at the system's relation over the declarative
    rules. *)
Local Notation RTy := (RedTyEq (ta := de)).
Local Notation RTm := (RedTmEq (ta := de)).
Local Notation h_level := (fun _ _ _ _ _ _ h h' => RedTmEq_level h h').
Local Notation h_refl_l := (fun _ _ _ _ h => RedTyEq_refl_l h).
Local Notation h_escty := (fun _ _ _ _ h => escape_RedTyEq h).
Local Notation h_esctm := (fun _ _ _ _ _ h => escape_RedTmEq h).
Local Notation h_vtm := (fun _ _ _ _ _ h => VTmEq_RedTmEq h).
Local Notation FD := (Fundamental (H := DeclarativeTypingProperties)).
Local Notation Subst X :=
  (X RTy RTm h_level h_refl_l h_escty h_esctm h_vtm (fst (snd FD))
    (fst (snd (snd FD))) (fst (snd (snd (snd FD)))) (snd (snd (snd (snd FD))))).

(** Types, terms and conversions under convertible substitutions. *)
Theorem typing_subst_conv {Γ Δ σ σ'} :
  [|- Δ] -> [Δ |-s σ ≅ σ' : Γ] ->
  (forall A, [Γ |- A] -> inhabited ([Δ |- A[σ] ≅ A[σ']])) ×
  (forall A t, [Γ |- t : A] -> inhabited ([Δ |- t[σ] ≅ t[σ'] : A[σ]])) ×
  (forall A B, [Γ |- A ≅ B] -> inhabited ([Δ |- A[σ] ≅ B[σ']])) ×
  (forall A t u, [Γ |- t ≅ u : A] ->
    inhabited ([Δ |- t[σ] ≅ u[σ'] : A[σ]])).
Proof. exact (Subst FundamentalSubstProp.typing_subst_conv_prop). Qed.

(** Substitution of convertible terms for the last variable. *)
Corollary typing_subst1_conv Γ T t t' : [Γ |- t ≅ t' : T] ->
  (forall A, [Γ,, T |- A] -> inhabited ([Γ |- A[t..] ≅ A[t'..]])) ×
  (forall A u, [Γ,, T |- u : A] -> inhabited ([Γ |- u[t..] ≅ u[t'..] : A[t..]])) ×
  (forall A B, [Γ,, T |- A ≅ B] -> inhabited ([Γ |- A[t..] ≅ B[t'..]])) ×
  (forall A u v, [Γ,, T |- u ≅ v : A] ->
    inhabited ([Γ |- u[t..] ≅ v[t'..] : A[t..]])).
Proof.
  exact (Subst FundamentalSubstProp.typing_subst1_conv_prop
    (fun _ h => subst_refl (id_subst _ h)) Γ T t t').
Qed.
