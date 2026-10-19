(** The cases of stability under weakening of D2-W for the computation
    term of J, [tIdElimComp], its typing and its congruence, stated as
    lemmas for the mutual induction in
    MLTTSigmaId_WeakJ.TypingProperties.DeclarativeProperties.

    Source: Written here, in the form of the cases of J in
    MLTTSigmaId_WeakJ.TypingProperties.WeakeningCases, which are adapted
    from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard, Pédrot and
    Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/DeclarativeProperties.v at commit 9ca549d.

    System: MLTTSigmaId_WeakJ. Layer: syntactic metatheory.
    Dependencies: MLTTSigmaId_WeakJ.Syntax.All,
    MLTTSigmaId_WeakJ.DeclarativeTyping,
    MLTTSigmaId_WeakJ.DeclarativeInstances,
    MLTTSigmaId_WeakJ.TypingProperties.WeakeningCases.

    License: MIT. *)

From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import DeclarativeTyping
  DeclarativeInstances.
From Loquat.MLTTSigmaId_WeakJ.TypingProperties Require Import WeakeningCases.

Import DeclarativeTypingData.

Lemma wk_tm_IdElimComp Γ A x P hr : [Γ |- A] -> WkTy Γ A -> [Γ |- x : A] ->
  WkTm Γ A x -> [Γ,, A,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P] ->
  WkTy (Γ,, A,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)) P ->
  [Γ |- hr : P[tRefl A x .: x..]] -> WkTm Γ P[tRefl A x .: x..] hr ->
  WkTm Γ (tId P[tRefl A x .: x..] (tIdElim A x P hr x (tRefl A x)) hr)
    (tIdElimComp A x P hr).
Proof.
  unfold_wk; intros * ? IHA ? IHx ? IHP ? IHhr Δ ρ ?.
  rewrite <- wk_idElimComp, <- wk_Id, <- wk_idElim, <- wk_refl.
  erewrite subst_ren_wk_up2.
  constructor; eauto.
  + rewrite 2!(wk_up_wk1 ρ); now apply wk_idElim_motive.
  + rewrite wk_refl, <- subst_ren_wk_up2; eauto.
Qed.

Lemma wk_tmeq_IdElimComp Γ A A' x x' P P' hr hr' : [Γ |- A] -> WkTy Γ A ->
  [Γ |- x : A] -> WkTm Γ A x -> [Γ |- A ≅ A'] -> WkTyEq Γ A A' ->
  [Γ |- x ≅ x' : A] -> WkTmEq Γ A x x' ->
  [Γ,, A,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P ≅ P'] ->
  WkTyEq (Γ,, A,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)) P P' ->
  [Γ |- hr ≅ hr' : P[tRefl A x .: x..]] ->
  WkTmEq Γ P[tRefl A x .: x..] hr hr' ->
  WkTmEq Γ (tId P[tRefl A x .: x..] (tIdElim A x P hr x (tRefl A x)) hr)
    (tIdElimComp A x P hr) (tIdElimComp A' x' P' hr').
Proof.
  unfold_wk; intros * _ IHA0 _ IHx0 _ IHA _ IHx _ IHP _ IHhr Δ ρ ?.
  rewrite <- 2!wk_idElimComp, <- wk_Id, <- wk_idElim, <- wk_refl.
  erewrite subst_ren_wk_up2.
  assert [|- Δ ,, A⟨ρ⟩] by (constructor; tea; eauto).
  constructor; eauto.
  + rewrite 2!(wk_up_wk1 ρ).
    eapply IHP; constructor; tea.
    rewrite <- wk_Id; constructor.
    * rewrite <- wk_up_wk1, wk_step_wk1; eauto.
    * rewrite <- 2!wk_up_wk1, 2!wk_step_wk1; eauto.
    * rewrite <- wk_up_wk1, wk1_ren_on; cbn; constructor; tea; constructor.
  + rewrite wk_refl, <- subst_ren_wk_up2; eauto.
Qed.
