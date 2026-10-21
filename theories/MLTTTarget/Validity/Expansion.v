(** Closure of D5's validity under weak-head expansion on the left: a
    type or term whose substitutions reduce to those of a valid one is
    valid with it.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Properties.v at commit 9ca549d (redSubstValid),
    for D5's validity.

    The file is D3's MLTTUniverses.Validity.Expansion,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def,
    MLTTTarget.LogicalRelation.Escape, .Reduction,
    MLTTTarget.Validity.Validity, .Structural.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape Reduction.
From Loquat.MLTTTarget.Validity Require Import Validity Structural.

Section Expansion.
  Context `{GenericTypingProperties}.

  Theorem VTyEq_red_l {l Γ A A' B S} :
    VCtx Γ S -> [Γ ||-v<l> A ≅ B] ->
    (forall Δ σ σ', S Δ σ σ' -> inhabited ([Δ |- A'[σ] ⤳* A[σ]])) ->
    [Γ ||-v<l> A' ≅ B].
  Proof.
    intros h hAB hred; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    pose proof (VTyEq_at hAB h _ _ _ hσ) as hABσ.
    destruct (escape_RedTyEq hABσ) as [[_ tyB _]].
    destruct (hred _ _ _ hσ) as [r].
    exact (RedTyEq_redSubst hABσ r (redty_refl tyB)).
  Qed.

  Theorem VTmEq_red_l {l Γ t t' u A S} :
    VCtx Γ S -> [Γ ||-v<l> t ≅ u : A] ->
    (forall Δ σ σ', S Δ σ σ' -> inhabited ([Δ |- t'[σ] ⤳* t[σ] : A[σ]])) ->
    [Γ ||-v<l> t' ≅ u : A].
  Proof.
    intros h htu hred; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    destruct (VTmEq_at htu h _ _ _ hσ) as [hA htuσ]; split; [exact hA|].
    destruct (escape_RedTmEq htuσ) as [[_ tyu _]].
    destruct (hred _ _ _ hσ) as [r].
    exact (RedTmEq_redSubst htuσ r (redtm_refl tyu)).
  Qed.

End Expansion.
