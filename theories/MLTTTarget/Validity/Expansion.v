(** Closure of D5's validity under weak-head expansion on the left: a
    type or term whose substitutions reduce to those of a valid one is
    valid with it. Both are instances of LibLogRel's
    ValidityExpansionProp.v.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Properties.v at commit 9ca549d (redSubstValid),
    for D5's validity.

    The file is D3's MLTTUniverses.Validity.Expansion,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape Reduction Irrelevance
  Conversion.
From Loquat.MLTTTarget.Validity Require Import Validity.

From Loquat.LibLogRel Require ValidityExpansionProp.

Section Expansion.
  Context `{GenericTypingProperties}.

  (** The relation's laws that the library's lemmas take. *)
  Local Notation h_level := (fun _ _ _ _ _ _ h h' => RedTmEq_level h h').
  Local Notation h_refl_l := (fun _ _ _ _ h => RedTyEq_refl_l h).

  (** The relation is closed under a reduction on the left. *)
  Let h_tyred {l Γ A A' B} : [Γ ||-<l> A ≅ B] -> [Γ |- A' ⤳* A] -> [Γ ||-<l> A' ≅ B].
  Proof.
    intros h r; destruct (escape_RedTyEq h) as [[_ tyB _]].
    exact (RedTyEq_redSubst h r (redty_refl tyB)).
  Qed.

  Let h_tmred {l Γ t t' u A} : [Γ ||-<l> t ≅ u : A] -> [Γ |- t' ⤳* t : A] -> [Γ ||-<l> t' ≅ u : A].
  Proof.
    intros h r; destruct (escape_RedTmEq h) as [[_ tyu _]].
    exact (RedTmEq_redSubst h r (redtm_refl tyu)).
  Qed.

  Theorem VTyEq_red_l {l Γ A A' B S} :
    VCtx Γ S -> [Γ ||-v<l> A ≅ B] ->
    (forall Δ σ σ', S Δ σ σ' -> inhabited ([Δ |- A'[σ] ⤳* A[σ]])) ->
    [Γ ||-v<l> A' ≅ B].
  Proof. exact (ValidityExpansionProp.VTyEq_red_l_prop RedTyEq RedTmEq h_level h_refl_l _ (@h_tyred)). Qed.

  Theorem VTmEq_red_l {l Γ t t' u A S} :
    VCtx Γ S -> [Γ ||-v<l> t ≅ u : A] ->
    (forall Δ σ σ', S Δ σ σ' -> inhabited ([Δ |- t'[σ] ⤳* t[σ] : A[σ]])) ->
    [Γ ||-v<l> t' ≅ u : A].
  Proof. exact (ValidityExpansionProp.VTmEq_red_l_prop RedTyEq RedTmEq h_level h_refl_l _ (@h_tmred)). Qed.

End Expansion.
