(** Validity of D5's empty type: in a valid context, the empty type is
    a valid type at every level, the code [cEmpty j] is a valid term of
    [U j], and the eliminator maps valid arguments to valid results.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Empty.v at commit 9ca549d
    (emptyValid, emptyValidU, emptyElimCongValid).

    The file is D3's MLTTUniverses.Validity.Introductions.Empty,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def,
    MLTTTarget.LogicalRelation.Escape,
    MLTTTarget.LogicalRelation.Introductions.Universe, .Empty,
    MLTTTarget.Validity.Validity, .Properties, .Structural,
    .Substitution.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Import
  Universe Empty.
From Loquat.MLTTTarget.Validity Require Import Validity Properties
  Structural Substitution.

Section Empty.
  Context `{GenericTypingProperties}.

  Theorem VTyEq_empty {l Γ} : [||-v Γ] -> [Γ ||-v<l> tEmpty].
  Proof.
    intros [S h]; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    destruct (VCtx_wf h hσ) as [wfΔ]; exact (RedTyEq_empty wfΔ).
  Qed.

  Theorem VTmEq_cEmpty {l Γ j} :
    [||-v Γ] -> j < l -> [Γ ||-v<l> cEmpty j : U j].
  Proof.
    intros [S h] hj; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    destruct (VCtx_wf h hσ) as [wfΔ].
    split; [exact (RedTyEq_U wfΔ hj)|exact (RedTmEq_cEmpty wfΔ hj)].
  Qed.

  (** The eliminator. *)
  Theorem VTmEq_emptyElim {l Γ P Q e e'} :
    [Γ ,, tEmpty ||-v<l> P ≅ Q] -> [Γ ||-v<l> e ≅ e' : tEmpty] ->
    [Γ ||-v<l> tEmptyElim P e ≅ tEmptyElim Q e' : P[e..]].
  Proof.
    intros hPQ he.
    pose proof (VTyEq_subst1 (VTyEq_refl_l hPQ)
      (VTmEq_trans he (VTmEq_sym he))) as hPe.
    destruct (VTyEq_ctx hPQ) as [S' h'].
    destruct he as [S [h he]]; exists S; split; [exact h|].
    intros Δ σ σ' hσ; split; [exact (VTyEq_at hPe h _ _ _ hσ)|].
    destruct (VCtx_up h' h hσ) as [_ hup].
    destruct (escape_RedTyEq (VTyEq_at hPQ h' _ _ _ hup)) as [[tyP tyQ cPQ]].
    destruct (he _ _ _ hσ) as [_ heσ].
    rewrite singleSubstComm'; cbn.
    refine (RedTmEq_emptyElim tyP tyQ cPQ _ heσ).
    intros m m' hm; rewrite 2!up_single_subst.
    exact (VTyEq_at hPQ h' _ _ _ (VCtx_scons h' h hσ hm)).
  Qed.

End Empty.
