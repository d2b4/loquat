(** Validity of D5's variables: a variable of a valid context is valid
    at its type, at the level at which the context's validity makes
    that type reducible.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Var.v at commit 9ca549d, by
    induction on the context's validity and on the variable's position.

    The file is D3's MLTTUniverses.Validity.Introductions.Var,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def,
    MLTTTarget.Validity.Validity.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.Validity Require Import Validity.

Section Var.
  Context `{GenericTypingProperties}.

  (** Related substitutions send each variable to reducibly equal terms
      at its type. *)
  Lemma VCtx_var {Γ S n A} :
    VCtx Γ S -> in_ctx Γ n A ->
    exists l, forall Δ σ σ', S Δ σ σ' ->
      [Δ ||-<l> A[σ] ≅ A[σ']] /\ [Δ ||-<l> σ n ≅ σ' n : A[σ]].
  Proof.
    intros h; revert n A; induction h as [S hS|Γ A l S S' h ih hA hS'];
      intros n B hin; inversion hin as [? ? e|? d ? n' hin' e]; subst.
    - exists l; intros Δ σ σ' hσ; destruct (proj1 (hS' _ _ _) hσ) as [htl hhd].
      replace A⟨↑⟩[σ] with A[↑ >> σ] by (now bsimpl).
      replace A⟨↑⟩[σ'] with A[↑ >> σ'] by (now bsimpl).
      exact (conj (hA _ _ _ htl) hhd).
    - destruct (ih _ _ hin') as [l' hl']; exists l'; intros Δ σ σ' hσ.
      destruct (proj1 (hS' _ _ _) hσ) as [htl _].
      replace d⟨↑⟩[σ] with d[↑ >> σ] by (now bsimpl).
      replace d⟨↑⟩[σ'] with d[↑ >> σ'] by (now bsimpl).
      exact (hl' _ _ _ htl).
  Qed.

  Theorem VTmEq_var {Γ n A} :
    [||-v Γ] -> in_ctx Γ n A -> exists l, [Γ ||-v<l> tRel n : A].
  Proof.
    intros [S h] hin; destruct (VCtx_var h hin) as [l hl].
    exists l, S; split; [exact h|]; exact hl.
  Qed.

End Var.
