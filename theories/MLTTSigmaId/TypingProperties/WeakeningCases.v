(** The cases of stability under weakening of D2 for the terms and term
    conversions of Σ and identity types, stated as lemmas so that the
    mutual induction in MLTTSigmaId.TypingProperties.DeclarativeProperties
    fits in one file.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/DeclarativeProperties.v at commit 9ca549d,
    the corresponding cases of the proof of typing_wk.

    System: MLTTSigmaId. Layer: syntactic metatheory.
    Dependencies: MLTTSigmaId.Syntax.All, LibLogRel.GenericProperties,
    LibLogRel.SigIdGenericConsequences,
    MLTTSigmaId.DeclarativeTyping, MLTTSigmaId.DeclarativeInstances,
    Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTSigmaId.Syntax Require Import All.
From Loquat.LibLogRel Require Import GenericProperties SigIdGenericConsequences.
From Loquat.MLTTSigmaId Require Import DeclarativeTyping
  DeclarativeInstances.

Import DeclarativeTypingData.

(** The predicates proved by weakening, one for each judgment. *)

Definition WkTy (Γ : context) (A : term) :=
  forall Δ (ρ : Δ ≤ Γ), [|- Δ ] -> [Δ |- A⟨ρ⟩].
Definition WkTm (Γ : context) (A t : term) :=
  forall Δ (ρ : Δ ≤ Γ), [|- Δ ] -> [Δ |- t⟨ρ⟩ : A⟨ρ⟩].
Definition WkTyEq (Γ : context) (A B : term) :=
  forall Δ (ρ : Δ ≤ Γ), [|- Δ ] -> [Δ |- A⟨ρ⟩ ≅ B⟨ρ⟩].
Definition WkTmEq (Γ : context) (A t u : term) :=
  forall Δ (ρ : Δ ≤ Γ), [|- Δ ] -> [Δ |- t⟨ρ⟩ ≅ u⟨ρ⟩ : A⟨ρ⟩].

Ltac unfold_wk := unfold WkTy, WkTm, WkTyEq, WkTmEq.

(** The weakened context of the motive of J is well-formed. *)
Lemma wk_idElim_motive {Γ Δ A x P} (ρ : Δ ≤ Γ) : [|- Δ] -> [Γ |- A] -> WkTy Γ A ->
  WkTm Γ A x -> [Γ,, A,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P] ->
  WkTy (Γ,, A,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)) P ->
  [Δ,, A⟨ρ⟩,, tId A⟨@wk1 Γ A⟩⟨wk_up A ρ⟩ x⟨@wk1 Γ A⟩⟨wk_up A ρ⟩ (tRel 0) |-
    P⟨wk_up (tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)) (wk_up A ρ)⟩].
Proof.
  unfold_wk; intros ? _ IHA IHx _ IHP.
  assert [|- Δ ,, A⟨ρ⟩] by (constructor; tea; eauto).
  eapply IHP; constructor; tea.
  rewrite <- wk_Id; constructor.
  * rewrite <- wk_up_wk1, wk_step_wk1; eauto.
  * rewrite <- 2!wk_up_wk1, 2!wk_step_wk1; eauto.
  * rewrite <- wk_up_wk1, wk1_ren_on; cbn; constructor; tea; constructor.
Qed.

(** ** Typing *)

Lemma wk_tm_sig Γ A B : [Γ |- A : U] -> WkTm Γ U A -> [Γ,, A |- B : U] ->
  WkTm (Γ,, A) U B -> WkTm Γ U (tSig A B).
Proof.
  unfold_wk; intros ? ih1 ? ih2 ** ; rewrite <- wk_sig; cbn.
  constructor.
  1: now eapply ih1.
  eapply ih2 ; constructor; eauto.
  now constructor.
Qed.

Lemma wk_tm_pair Γ A B a b : [Γ |- A] -> WkTy Γ A -> [Γ,, A |- B] ->
  WkTy (Γ,, A) B -> [Γ |- a : A] -> WkTm Γ A a -> [Γ |- b : B[a..]] ->
  WkTm Γ B[a..] b -> WkTm Γ (tSig A B) (tPair A B a b).
Proof.
  unfold_wk; intros ? ihA ? ihB ? iha ? ihb **.
  rewrite <- wk_sig; rewrite <- wk_pair.
  constructor; eauto.
  1: eapply ihB; constructor; eauto.
  rewrite <- subst_ren_wk_up.
  now eapply ihb.
Qed.

Lemma wk_tm_fst Γ A B p : [Γ |- p : tSig A B] -> WkTm Γ (tSig A B) p ->
  WkTm Γ A (tFst p).
Proof. unfold_wk; intros; cbn; econstructor; eauto. Qed.

Lemma wk_tm_snd Γ A B p : [Γ |- p : tSig A B] -> WkTm Γ (tSig A B) p ->
  WkTm Γ B[(tFst p)..] (tSnd p).
Proof.
  unfold_wk; intros ? ih **.
  unshelve erewrite subst_ren_wk_up; tea.
  econstructor; now eapply ih.
Qed.

Lemma wk_tm_Id Γ A x y : [Γ |- A : U] -> WkTm Γ U A -> [Γ |- x : A] ->
  WkTm Γ A x -> [Γ |- y : A] -> WkTm Γ A y -> WkTm Γ U (tId A x y).
Proof. unfold_wk; intros * _ IHA _ IHx _ IHy **; rewrite <- wk_Id; constructor; eauto. Qed.

Lemma wk_tm_refl Γ A x : [Γ |- A] -> WkTy Γ A -> [Γ |- x : A] -> WkTm Γ A x ->
  WkTm Γ (tId A x x) (tRefl A x).
Proof.
  unfold_wk; intros * _ IHA _ IHx **; rewrite <- wk_Id, <- wk_refl.
  constructor; eauto.
Qed.

Lemma wk_tm_IdElim Γ A x P hr y e : [Γ |- A] -> WkTy Γ A -> [Γ |- x : A] ->
  WkTm Γ A x -> [Γ,, A,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P] ->
  WkTy (Γ,, A,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)) P ->
  [Γ |- hr : P[tRefl A x .: x..]] -> WkTm Γ P[tRefl A x .: x..] hr ->
  [Γ |- y : A] -> WkTm Γ A y -> [Γ |- e : tId A x y] -> WkTm Γ (tId A x y) e ->
  WkTm Γ P[e .: y..] (tIdElim A x P hr y e).
Proof.
  unfold_wk; intros * ? IHA ? IHx ? IHP ? IHhr ? IHy ? IHe Δ ρ ?.
  rewrite <- wk_idElim.
  erewrite subst_ren_wk_up2.
  constructor; eauto.
  + rewrite 2!(wk_up_wk1 ρ); now apply wk_idElim_motive.
  + rewrite wk_refl, <- subst_ren_wk_up2; eauto.
Qed.

(** ** Conversion of terms *)

Lemma wk_tmeq_sig Γ A A' B B' : [Γ |- A : U] -> WkTm Γ U A ->
  [Γ |- A ≅ A' : U] -> WkTmEq Γ U A A' -> [Γ,, A |- B ≅ B' : U] ->
  WkTmEq (Γ,, A) U B B' -> WkTmEq Γ U (tSig A B) (tSig A' B').
Proof.
  unfold_wk; intros * ????? ih ** ; do 2 rewrite <- wk_sig.
  constructor; eauto.
  eapply ih; constructor; tea; constructor; eauto.
Qed.

Lemma wk_tmeq_pair Γ A A' A'' B B' B'' a a' b b' : [Γ |- A] -> WkTy Γ A ->
  [Γ |- A ≅ A'] -> WkTyEq Γ A A' -> [Γ |- A ≅ A''] -> WkTyEq Γ A A'' ->
  [Γ,, A |- B ≅ B'] -> WkTyEq (Γ,, A) B B' -> [Γ,, A |- B ≅ B''] ->
  WkTyEq (Γ,, A) B B'' -> [Γ |- a ≅ a' : A] -> WkTmEq Γ A a a' ->
  [Γ |- b ≅ b' : B[a..]] -> WkTmEq Γ B[a..] b b' ->
  WkTmEq Γ (tSig A B) (tPair A' B' a b) (tPair A'' B'' a' b').
Proof.
  unfold_wk; intros * ? ihA₀ ? ihA ? ihA' ? ihB ? ihB' ? iha ? ihb Δ ρ **.
  rewrite <- wk_sig, <- !wk_pair.
  assert [|-[de] Δ,, A⟨ρ⟩] by now constructor.
  constructor; eauto.
  rewrite <- subst_ren_wk_up; now apply ihb.
Qed.

Lemma wk_tmeq_pair_eta Γ A B p : [Γ |- p : tSig A B] -> WkTm Γ (tSig A B) p ->
  WkTmEq Γ (tSig A B) (tPair A B (tFst p) (tSnd p)) p.
Proof.
  unfold_wk; intros * ? ihp Δ ρ **.
  rewrite <- wk_sig, <- wk_pair.
  constructor; rewrite wk_sig; eauto.
Qed.

Lemma wk_tmeq_fst Γ A B p p' : [Γ |- p ≅ p' : tSig A B] ->
  WkTmEq Γ (tSig A B) p p' -> WkTmEq Γ A (tFst p) (tFst p').
Proof. unfold_wk; intros * ? ih **. econstructor; now eapply ih. Qed.

Lemma wk_tmeq_fst_beta Γ A B a b : [Γ |- A] -> WkTy Γ A -> [Γ,, A |- B] ->
  WkTy (Γ,, A) B -> [Γ |- a : A] -> WkTm Γ A a -> [Γ |- b : B[a..]] ->
  WkTm Γ B[a..] b -> WkTmEq Γ A (tFst (tPair A B a b)) a.
Proof.
  unfold_wk; intros * ??? ihB ** ; rewrite <- wk_fst; rewrite <- wk_pair.
  constructor; eauto.
  1: eapply ihB; constructor; eauto.
  rewrite <- subst_ren_wk_up; eauto.
Qed.

Lemma wk_tmeq_snd Γ A B p p' : [Γ |- p ≅ p' : tSig A B] ->
  WkTmEq Γ (tSig A B) p p' -> WkTmEq Γ B[(tFst p)..] (tSnd p) (tSnd p').
Proof.
  unfold_wk; intros * ? ih **.
  unshelve erewrite subst_ren_wk_up; tea; cbn.
  econstructor; now eapply ih.
Qed.

Lemma wk_tmeq_snd_beta Γ A B a b : [Γ |- A] -> WkTy Γ A -> [Γ,, A |- B] ->
  WkTy (Γ,, A) B -> [Γ |- a : A] -> WkTm Γ A a -> [Γ |- b : B[a..]] ->
  WkTm Γ B[a..] b ->
  WkTmEq Γ B[(tFst (tPair A B a b))..] (tSnd (tPair A B a b)) b.
Proof.
  unfold_wk; intros * ??? ihB **.
  rewrite <- wk_snd; rewrite <- wk_pair.
  unshelve erewrite subst_ren_wk_up.
  2:constructor; eauto.
  1: eapply ihB; constructor; eauto.
  rewrite <- subst_ren_wk_up; eauto.
Qed.

Lemma wk_tmeq_Id Γ A A' x x' y y' : [Γ |- A ≅ A' : U] -> WkTmEq Γ U A A' ->
  [Γ |- x ≅ x' : A] -> WkTmEq Γ A x x' -> [Γ |- y ≅ y' : A] ->
  WkTmEq Γ A y y' -> WkTmEq Γ U (tId A x y) (tId A' x' y').
Proof.
  unfold_wk; intros * _ IHA _ IHx _ IHy **.
  rewrite <- 2! wk_Id; constructor; eauto.
Qed.

Lemma wk_tmeq_refl Γ A A' x x' : [Γ |- A ≅ A'] -> WkTyEq Γ A A' ->
  [Γ |- x ≅ x' : A] -> WkTmEq Γ A x x' ->
  WkTmEq Γ (tId A x x) (tRefl A x) (tRefl A' x').
Proof.
  unfold_wk; intros * _ IHA _ IHx **.
  rewrite <- 2!wk_refl, <- wk_Id; constructor; eauto.
Qed.

Lemma wk_tmeq_IdElim Γ A A' x x' P P' hr hr' y y' e e' : [Γ |- A] -> WkTy Γ A ->
  [Γ |- x : A] -> WkTm Γ A x -> [Γ |- A ≅ A'] -> WkTyEq Γ A A' ->
  [Γ |- x ≅ x' : A] -> WkTmEq Γ A x x' ->
  [Γ,, A,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P ≅ P'] ->
  WkTyEq (Γ,, A,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)) P P' ->
  [Γ |- hr ≅ hr' : P[tRefl A x .: x..]] ->
  WkTmEq Γ P[tRefl A x .: x..] hr hr' -> [Γ |- y ≅ y' : A] ->
  WkTmEq Γ A y y' -> [Γ |- e ≅ e' : tId A x y] -> WkTmEq Γ (tId A x y) e e' ->
  WkTmEq Γ P[e .: y..] (tIdElim A x P hr y e) (tIdElim A' x' P' hr' y' e').
Proof.
  unfold_wk; intros * _ IHA0 _ IHx0 _ IHA _ IHx _ IHP _ IHhr _ IHy _ IHe **.
  rewrite <- 2!wk_idElim; erewrite subst_ren_wk_up2.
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

Lemma wk_tmeq_IdElimRefl Γ A x P hr y A' z : [Γ |- A] -> WkTy Γ A ->
  [Γ |- x : A] -> WkTm Γ A x ->
  [Γ,, A,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P] ->
  WkTy (Γ,, A,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)) P ->
  [Γ |- hr : P[tRefl A x .: x..]] -> WkTm Γ P[tRefl A x .: x..] hr ->
  [Γ |- y : A] -> WkTm Γ A y -> [Γ |- A'] -> WkTy Γ A' -> [Γ |- z : A] ->
  WkTm Γ A z -> [Γ |- A ≅ A'] -> WkTyEq Γ A A' -> [Γ |- x ≅ y : A] ->
  WkTmEq Γ A x y -> [Γ |- x ≅ z : A] -> WkTmEq Γ A x z ->
  WkTmEq Γ P[tRefl A' z .: y..] (tIdElim A x P hr y (tRefl A' z)) hr.
Proof.
  intros * ? IHA ? IHx ? IHP ?? ?? ?? ?? ?? ?? ??; unfold_wk; intros Δ ρ **.
  rewrite <- wk_idElim; erewrite subst_ren_wk_up2.
  assert [|- Δ ,, A⟨ρ⟩] by (constructor; tea; eauto).
  constructor; eauto.
  + rewrite 2!(wk_up_wk1 ρ); now apply wk_idElim_motive.
  + rewrite wk_refl, <- subst_ren_wk_up2; eauto.
Qed.
