(** Validity of D5's variables: a variable of a valid context is valid
    at its type, at the level at which the context's validity makes
    that type reducible. Both lemmas are instances of LibLogRel's
    ValidityIntroVarProp.v.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Var.v at commit 9ca549d, by
    induction on the context's validity and on the variable's position.

    The file is D3's MLTTUniverses.Validity.Introductions.Var,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.Validity Require Import Validity.
From Loquat.LibLogRel Require ValidityIntroVarProp.

Section Var.
  Context `{GenericTypingProperties}.

  (** Related substitutions send each variable to reducibly equal terms
      at its type. *)
  Lemma VCtx_var {Γ S n A} :
    VCtx Γ S -> in_ctx Γ n A ->
    exists l, forall Δ σ σ', S Δ σ σ' ->
      [Δ ||-<l> A[σ] ≅ A[σ']] /\ [Δ ||-<l> σ n ≅ σ' n : A[σ]].
  Proof. exact (ValidityIntroVarProp.VCtx_var_prop RedTyEq RedTmEq). Qed.

  Theorem VTmEq_var {Γ n A} :
    [||-v Γ] -> in_ctx Γ n A -> exists l, [Γ ||-v<l> tRel n : A].
  Proof. exact (ValidityIntroVarProp.VTmEq_var_prop RedTyEq RedTmEq). Qed.

End Var.
