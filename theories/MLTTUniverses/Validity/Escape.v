(** The relation of a valid context of D3 relates the identity
    substitution to itself, so a valid context is well-formed, and
    valid types and terms are reducible, hence well-typed and
    convertible.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Properties.v at commit 9ca549d: its soundCtxId
    and idSubst (the identity substitution is valid), escapeValidTy
    and escapeValidTm, for D3's validity, by induction on the
    context's validity.

    System: MLTTUniverses. Layer: semantic metatheory.
    Dependencies: MLTTUniverses.Syntax.All, MLTTUniverses.GenericAll,
    MLTTUniverses.LogicalRelation.Definition.Def,
    MLTTUniverses.LogicalRelation.Escape, .Neutral,
    MLTTUniverses.Validity.Validity, .Properties.

    License: MIT. *)

From Loquat.MLTTUniverses.Syntax Require Import All.
From Loquat.MLTTUniverses Require Import GenericAll.
From Loquat.MLTTUniverses.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTUniverses.LogicalRelation Require Import Escape Neutral.
From Loquat.MLTTUniverses.Validity Require Import Validity Properties.

Section Escape.
  Context `{GenericTypingProperties}.

  (** A valid context is well-formed, and its relation relates the
      identity substitution to itself. *)
  Lemma VCtx_id {Γ S} : VCtx Γ S -> inhabited ([|- Γ]) /\ S Γ tRel tRel.
  Proof.
    intros h; induction h as [S hS|Γ A l S S' h [[wfΓ] hid] hA hS'].
    - split; [constructor; apply wfc_nil|apply hS; constructor; apply wfc_nil].
    - pose proof (hA _ _ _ hid) as hAid; rewrite instId'_term in hAid.
      destruct (escape_RedTyEq hAid) as [[tyA _ _]].
      assert (wfΓA : [|- Γ ,, A]) by (apply wfc_cons; assumption).
      split; [constructor; exact wfΓA|].
      assert (htl : S (Γ ,, A) (↑ >> tRel) (↑ >> tRel)).
      { exact (VCtx_ext (τ := ↑ >> tRel) (τ' := ↑ >> tRel) h
          (VCtx_wk (@wk1 Γ A) h wfΓA hid)
          (fun n => wk1_ren_on Γ A (tRel n)) (fun n => wk1_ren_on Γ A (tRel n))). }
      apply hS'; split; [exact htl|].
      pose proof (hA _ _ _ htl) as hA1.
      replace A[↑ >> tRel] with A⟨↑⟩ in * by (apply rinstInst'_term).
      destruct (escape_RedTyEq hA1) as [[_ _ cA1]].
      exact (RedTmEq_var0 hA1 cA1 tyA).
  Qed.

  Lemma VCtxOk_wf {Γ} : [||-v Γ] -> inhabited ([|- Γ]).
  Proof. intros [S h]; exact (proj1 (VCtx_id h)). Qed.

  (** Valid types and terms are reducible, at the identity
      substitution. *)
  Lemma VTyEq_RedTyEq {l Γ A B} : [Γ ||-v<l> A ≅ B] -> [Γ ||-<l> A ≅ B].
  Proof.
    intros [S [h hAB]]; pose proof (hAB _ _ _ (proj2 (VCtx_id h))) as hid.
    rewrite 2!instId'_term in hid; exact hid.
  Qed.

  Lemma VTmEq_RedTmEq {l Γ t u A} :
    [Γ ||-v<l> t ≅ u : A] -> [Γ ||-<l> t ≅ u : A].
  Proof.
    intros [S [h htu]]; pose proof (proj2 (htu _ _ _ (proj2 (VCtx_id h))))
      as hid.
    rewrite 3!instId'_term in hid; exact hid.
  Qed.

  (** So valid types and terms are well-typed and convertible. *)
  Theorem VTyEq_escape {l Γ A B} :
    [Γ ||-v<l> A ≅ B] -> inhabited (TypeConvWf Γ A B).
  Proof. intros h; exact (escape_RedTyEq (VTyEq_RedTyEq h)). Qed.

  Theorem VTmEq_escape {l Γ t u A} :
    [Γ ||-v<l> t ≅ u : A] -> inhabited (TermConvWf Γ A t u).
  Proof. intros h; exact (escape_RedTmEq (VTmEq_RedTmEq h)). Qed.

End Escape.
