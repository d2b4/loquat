(** The cases of stability under weakening of D5 for booleans and sums:
    their eliminators, injections and computation rules, stated as
    lemmas so that the mutual induction in
    MLTTTarget.TypingProperties.DeclarativeProperties fits in one file.

    Source: Written here, in the form of the cases of the proof of
    typing_wk in LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard, Pédrot
    and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/DeclarativeProperties.v at commit 9ca549d.

    System: MLTTTarget. Layer: syntactic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericConsequences,
    MLTTTarget.DeclarativeTyping, MLTTTarget.DeclarativeInstances,
    MLTTTarget.TypingProperties.WeakeningCases, Stdlib.

    License: MIT. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericConsequences DeclarativeTyping
  DeclarativeInstances.
From Loquat.MLTTTarget.TypingProperties Require Import WeakeningCases.

Import DeclarativeTypingData.

(** ** Renaming equations *)

(** The weakened contexts of the motive and branches are well formed. *)
Lemma wk_bool_ctx {Δ} : [|- Δ] -> [|- Δ,, tBool].
Proof. intros; constructor; tea; now constructor. Qed.

Lemma wk_sum_ctx {Γ Δ A B} (ρ : Δ ≤ Γ) : [|- Δ] -> WkTy Γ A -> WkTy Γ B ->
  [|- Δ,, tSum A⟨ρ⟩ B⟨ρ⟩].
Proof. unfold_wk; intros; constructor; tea; constructor; eauto. Qed.

Lemma wk_ty_sum Γ A B : WkTy Γ A -> WkTy Γ B -> WkTy Γ (tSum A B).
Proof. unfold_wk; intros; cbn; constructor; eauto. Qed.

(** ** Typing *)

Lemma wk_tm_boolElim Γ P ht hf b : WkTy (Γ,, tBool) P ->
  WkTm Γ P[tTrue..] ht -> WkTm Γ P[tFalse..] hf -> WkTm Γ tBool b ->
  WkTm Γ P[b..] (tBoolElim P ht hf b).
Proof.
  unfold_wk; intros ihP iht ihf ihb Δ ρ HΔ.
  erewrite (subst_ren_wk_up (A := tBool)); cbn.
  eapply wfTermBoolElim.
  - eapply ihP; now eapply wk_bool_ctx.
  - eapply typing_meta_conv; [now eapply iht|now bsimpl].
  - eapply typing_meta_conv; [now eapply ihf|now bsimpl].
  - now eapply ihb.
Qed.

Lemma wk_tm_inl Γ A B a : WkTy Γ A -> WkTy Γ B -> WkTm Γ A a ->
  WkTm Γ (tSum A B) (tInl A B a).
Proof. unfold_wk; intros; cbn; constructor; eauto. Qed.

Lemma wk_tm_inr Γ A B b : WkTy Γ A -> WkTy Γ B -> WkTm Γ B b ->
  WkTm Γ (tSum A B) (tInr A B b).
Proof. unfold_wk; intros; cbn; constructor; eauto. Qed.

Lemma wk_tm_sumElim Γ A B P hl hr s : WkTy Γ A -> WkTy Γ B ->
  WkTy (Γ,, tSum A B) P ->
  WkTm (Γ,, A) P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑ hl ->
  WkTm (Γ,, B) P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑ hr ->
  WkTm Γ (tSum A B) s -> WkTm Γ P[s..] (tSumElim A B P hl hr s).
Proof.
  unfold_wk; intros ihA ihB ihP ihl ihr ihs Δ ρ HΔ.
  rewrite <- !wk_sumElim.
  erewrite (subst_ren_wk_up (A := tSum A B)).
  eapply wfTermSumElim.
  1: now eapply ihA.
  1: now eapply ihB.
  - eapply ihP; now eapply wk_sum_ctx.
  - eapply typing_meta_conv.
    1: eapply ihl; constructor; [tea | now eapply ihA].
    now bsimpl.
  - eapply typing_meta_conv.
    1: eapply ihr; constructor; [tea | now eapply ihB].
    now bsimpl.
  - now eapply ihs.
Qed.

(** ** Conversion *)

Lemma wk_tyeq_sum Γ A A' B B' : WkTyEq Γ A A' -> WkTyEq Γ B B' ->
  WkTyEq Γ (tSum A B) (tSum A' B').
Proof. unfold_wk; intros; cbn; constructor; eauto. Qed.

Lemma wk_tmeq_unit_eta Γ t t' : WkTm Γ tUnit t -> WkTm Γ tUnit t' ->
  WkTmEq Γ tUnit t t'.
Proof. unfold_wk; intros iht iht' **; eapply TermUnitEta; [eapply iht|eapply iht']; tea. Qed.

Lemma wk_tmeq_boolElim Γ P P' ht ht' hf hf' b b' : WkTyEq (Γ,, tBool) P P' ->
  WkTmEq Γ P[tTrue..] ht ht' -> WkTmEq Γ P[tFalse..] hf hf' ->
  WkTmEq Γ tBool b b' ->
  WkTmEq Γ P[b..] (tBoolElim P ht hf b) (tBoolElim P' ht' hf' b').
Proof.
  unfold_wk; intros ihP iht ihf ihb Δ ρ HΔ.
  erewrite (subst_ren_wk_up (A := tBool)); cbn.
  eapply TermBoolElimCong.
  - eapply ihP; now eapply wk_bool_ctx.
  - eapply convtm_meta_conv; [now eapply iht|now bsimpl|reflexivity].
  - eapply convtm_meta_conv; [now eapply ihf|now bsimpl|reflexivity].
  - now eapply ihb.
Qed.

Lemma wk_tmeq_boolElimTrue Γ P ht hf : WkTy (Γ,, tBool) P ->
  WkTm Γ P[tTrue..] ht -> WkTm Γ P[tFalse..] hf ->
  WkTmEq Γ P[tTrue..] (tBoolElim P ht hf tTrue) ht.
Proof.
  unfold_wk; intros ihP iht ihf Δ ρ HΔ.
  erewrite (subst_ren_wk_up (A := tBool)); cbn.
  eapply TermBoolElimTrue.
  - eapply ihP; now eapply wk_bool_ctx.
  - eapply typing_meta_conv; [now eapply iht|now bsimpl].
  - eapply typing_meta_conv; [now eapply ihf|now bsimpl].
Qed.

Lemma wk_tmeq_boolElimFalse Γ P ht hf : WkTy (Γ,, tBool) P ->
  WkTm Γ P[tTrue..] ht -> WkTm Γ P[tFalse..] hf ->
  WkTmEq Γ P[tFalse..] (tBoolElim P ht hf tFalse) hf.
Proof.
  unfold_wk; intros ihP iht ihf Δ ρ HΔ.
  erewrite (subst_ren_wk_up (A := tBool)); cbn.
  eapply TermBoolElimFalse.
  - eapply ihP; now eapply wk_bool_ctx.
  - eapply typing_meta_conv; [now eapply iht|now bsimpl].
  - eapply typing_meta_conv; [now eapply ihf|now bsimpl].
Qed.

Lemma wk_tmeq_inl Γ A A' B B' a a' : WkTyEq Γ A A' -> WkTyEq Γ B B' ->
  WkTmEq Γ A a a' -> WkTmEq Γ (tSum A B) (tInl A B a) (tInl A' B' a').
Proof. unfold_wk; intros; cbn; constructor; eauto. Qed.

Lemma wk_tmeq_inr Γ A A' B B' b b' : WkTyEq Γ A A' -> WkTyEq Γ B B' ->
  WkTmEq Γ B b b' -> WkTmEq Γ (tSum A B) (tInr A B b) (tInr A' B' b').
Proof. unfold_wk; intros; cbn; constructor; eauto. Qed.

Lemma wk_tmeq_sumElim Γ A A' B B' P P' hl hl' hr hr' s s' :
  WkTy Γ A -> WkTy Γ B -> WkTyEq Γ A A' -> WkTyEq Γ B B' ->
  WkTyEq (Γ,, tSum A B) P P' ->
  WkTmEq (Γ,, A) P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑ hl hl' ->
  WkTmEq (Γ,, B) P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑ hr hr' ->
  WkTmEq Γ (tSum A B) s s' ->
  WkTmEq Γ P[s..] (tSumElim A B P hl hr s) (tSumElim A' B' P' hl' hr' s').
Proof.
  unfold_wk; intros ihA ihB ihAA ihBB ihP ihl ihr ihs Δ ρ HΔ.
  rewrite <- !wk_sumElim.
  erewrite (subst_ren_wk_up (A := tSum A B)).
  eapply TermSumElimCong.
  1: now eapply ihA.
  1: now eapply ihB.
  1: now eapply ihAA.
  1: now eapply ihBB.
  - eapply ihP; now eapply wk_sum_ctx.
  - eapply convtm_meta_conv.
    1: eapply ihl; constructor; [tea | now eapply ihA].
    1: now bsimpl.
    reflexivity.
  - eapply convtm_meta_conv.
    1: eapply ihr; constructor; [tea | now eapply ihB].
    1: now bsimpl.
    reflexivity.
  - now eapply ihs.
Qed.

Lemma wk_tmeq_sumElimInl Γ A B P hl hr A' B' a : WkTy Γ A -> WkTy Γ B ->
  WkTy (Γ,, tSum A B) P ->
  WkTm (Γ,, A) P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑ hl ->
  WkTm (Γ,, B) P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑ hr ->
  WkTy Γ A' -> WkTy Γ B' -> WkTyEq Γ A A' -> WkTyEq Γ B B' -> WkTm Γ A a ->
  WkTmEq Γ P[(tInl A' B' a)..] (tSumElim A B P hl hr (tInl A' B' a)) hl[a..].
Proof.
  unfold_wk; intros ihA ihB ihP ihl ihr ihA' ihB' ihAA ihBB iha Δ ρ HΔ.
  rewrite <- wk_sumElim.
  erewrite (subst_ren_wk_up (A := tSum A B)), (subst_ren_wk_up (A := A)).
  change (tInl A' B' a)⟨ρ⟩ with (tInl A'⟨ρ⟩ B'⟨ρ⟩ a⟨ρ⟩).
  eapply TermSumElimInl.
  6-10: first [now eapply ihA' | now eapply ihB' | now eapply ihAA
    | now eapply ihBB | now eapply iha | now eapply ihb].
  1: now eapply ihA.
  1: now eapply ihB.
  - eapply ihP; now eapply wk_sum_ctx.
  - eapply typing_meta_conv.
    1: eapply ihl; constructor; [tea | now eapply ihA].
    now bsimpl.
  - eapply typing_meta_conv.
    1: eapply ihr; constructor; [tea | now eapply ihB].
    now bsimpl.
Qed.

Lemma wk_tmeq_sumElimInr Γ A B P hl hr A' B' b : WkTy Γ A -> WkTy Γ B ->
  WkTy (Γ,, tSum A B) P ->
  WkTm (Γ,, A) P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑ hl ->
  WkTm (Γ,, B) P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑ hr ->
  WkTy Γ A' -> WkTy Γ B' -> WkTyEq Γ A A' -> WkTyEq Γ B B' -> WkTm Γ B b ->
  WkTmEq Γ P[(tInr A' B' b)..] (tSumElim A B P hl hr (tInr A' B' b)) hr[b..].
Proof.
  unfold_wk; intros ihA ihB ihP ihl ihr ihA' ihB' ihAA ihBB ihb Δ ρ HΔ.
  rewrite <- wk_sumElim.
  erewrite (subst_ren_wk_up (A := tSum A B)), (subst_ren_wk_up (A := B)).
  change (tInr A' B' b)⟨ρ⟩ with (tInr A'⟨ρ⟩ B'⟨ρ⟩ b⟨ρ⟩).
  eapply TermSumElimInr.
  6-10: first [now eapply ihA' | now eapply ihB' | now eapply ihAA
    | now eapply ihBB | now eapply iha | now eapply ihb].
  1: now eapply ihA.
  1: now eapply ihB.
  - eapply ihP; now eapply wk_sum_ctx.
  - eapply typing_meta_conv.
    1: eapply ihl; constructor; [tea | now eapply ihA].
    now bsimpl.
  - eapply typing_meta_conv.
    1: eapply ihr; constructor; [tea | now eapply ihB].
    now bsimpl.
Qed.
