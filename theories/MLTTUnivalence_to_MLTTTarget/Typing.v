(** The embedding of D3's terms into D5's preserves every declarative
    judgment of D3, and so every judgment of D4, whose judgments are
    D3's: each rule of D3 is sent to D5's rule of the same name.

    Source: Written here, following MLTTSigmaId_WeakJ_to_MLTTSigmaId's
    proof that the translation of D2-W into D2 preserves typing.

    System: MLTTUnivalence_to_MLTTTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.MLTTUniverses.Syntax Require Context.
From Loquat.MLTTUniverses Require DeclarativeInduction.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import DeclarativeTyping DeclarativeInstances.
From Loquat.MLTTUnivalence_to_MLTTTarget Require Import Syntax.

Import DeclarativeTypingData.

Module D3C := Loquat.MLTTUniverses.Syntax.Context.
Module D3I := Loquat.MLTTUniverses.DeclarativeInduction.

Lemma tr_in_ctx (Γ : D3C.context) n d : in_ctx Γ n d -> in_ctx (tr_ctx Γ) n (tr d).
Proof.
  induction 1; cbn; rewrite tr_ren; now constructor.
Qed.

Theorem tr_typing : D3I.WfDeclInductionConcl
  (fun Γ => [|- tr_ctx Γ])
  (fun Γ A => [tr_ctx Γ |- tr A])
  (fun Γ A t => [tr_ctx Γ |- tr t : tr A])
  (fun Γ A B => [tr_ctx Γ |- tr A ≅ tr B])
  (fun Γ A t u => [tr_ctx Γ |- tr t ≅ tr u : tr A]).
Proof.
  apply D3I.WfDeclInduction; intros.
  all: rewrite ?tr_subst1, ?tr_subst2, ?tr_elimSuccHypTy, ?tr_shift, ?tr_wk1 in *.
  all: cbn - [elimSuccHypTy] in *.
  all: rewrite ?tr_subst1, ?tr_subst2, ?tr_shift, ?tr_wk1 in *.
  all: try now (econstructor; eauto using tr_in_ctx).
Qed.
