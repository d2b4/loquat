(** The cases of stability under weakening of D3 for its universes:
    decoding, the codes, the lift, and the conversions that compute
    them, stated as lemmas so that the mutual induction in
    MLTTUniverses.TypingProperties.DeclarativeProperties fits in one
    file.

    Source: Written here, in the form of the cases of the proof of
    typing_wk of LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard, Pédrot
    and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/DeclarativeProperties.v at commit 9ca549d,
    as adapted in MLTTUniverses.TypingProperties.WeakeningCases.

    System: MLTTUniverses. Layer: syntactic metatheory.
    Dependencies: MLTTUniverses.Syntax.All, MLTTUniverses.DeclarativeTyping,
    MLTTUniverses.DeclarativeInstances,
    MLTTUniverses.TypingProperties.WeakeningCases, Stdlib.

    License: MIT. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTUniverses.Syntax Require Import All.
From Loquat.MLTTUniverses Require Import DeclarativeTyping DeclarativeInstances.
From Loquat.MLTTUniverses.TypingProperties Require Import WeakeningCases.

Import DeclarativeTypingData.

(** The context of a code under a binder stays well-formed. *)
Lemma wk_el_ctx {Γ Δ l a} (ρ : Δ ≤ Γ) : [|- Δ] -> WkTm Γ (U l) a ->
  [|- Δ,, tEl a⟨ρ⟩].
Proof.
  unfold_wk; intros HΔ iha.
  constructor; tea.
  econstructor; now eapply iha.
Qed.

(** ** Types and codes *)

Lemma wk_ty_el Γ l a : WkTm Γ (U l) a -> WkTy Γ (tEl a).
Proof.
  unfold_wk; intros iha **; cbn.
  econstructor; now eapply iha.
Qed.

Lemma wk_tm_cprod Γ l a b : WkTm Γ (U l) a -> WkTm (Γ,, tEl a) (U l) b ->
  WkTm Γ (U l) (cProd a b).
Proof.
  unfold_wk; intros iha ihb Δ ρ HΔ; rewrite <- wk_cprod; cbn.
  constructor.
  1: now eapply iha.
  eapply ihb with (ρ := wk_up _ ρ).
  now eapply wk_el_ctx.
Qed.

Lemma wk_tm_csig Γ l a b : WkTm Γ (U l) a -> WkTm (Γ,, tEl a) (U l) b ->
  WkTm Γ (U l) (cSig a b).
Proof.
  unfold_wk; intros iha ihb Δ ρ HΔ; rewrite <- wk_csig; cbn.
  constructor.
  1: now eapply iha.
  eapply ihb with (ρ := wk_up _ ρ).
  now eapply wk_el_ctx.
Qed.

Lemma wk_tm_cid Γ l a x y : WkTm Γ (U l) a -> WkTm Γ (tEl a) x ->
  WkTm Γ (tEl a) y -> WkTm Γ (U l) (cId a x y).
Proof.
  unfold_wk; intros iha ihx ihy Δ ρ HΔ; cbn.
  econstructor.
  - now eapply iha.
  - now eapply ihx.
  - now eapply ihy.
Qed.

Lemma wk_tm_clift Γ l a : WkTm Γ (U l) a -> WkTm Γ (U (S l)) (cLift a).
Proof.
  unfold_wk; intros iha Δ ρ HΔ; cbn.
  econstructor; now eapply iha.
Qed.

(** ** Conversion of types *)

Lemma wk_tyeq_el Γ l a a' : WkTmEq Γ (U l) a a' -> WkTyEq Γ (tEl a) (tEl a').
Proof.
  unfold_wk; intros iha Δ ρ HΔ; cbn.
  econstructor; now eapply iha.
Qed.

Lemma wk_tyeq_el_prod Γ l a b : WkTm Γ (U l) a -> WkTm (Γ,, tEl a) (U l) b ->
  WkTyEq Γ (tEl (cProd a b)) (tProd (tEl a) (tEl b)).
Proof.
  unfold_wk; intros iha ihb Δ ρ HΔ; cbn.
  econstructor.
  1: now eapply iha.
  eapply ihb with (ρ := wk_up _ ρ).
  now eapply wk_el_ctx.
Qed.

Lemma wk_tyeq_el_sig Γ l a b : WkTm Γ (U l) a -> WkTm (Γ,, tEl a) (U l) b ->
  WkTyEq Γ (tEl (cSig a b)) (tSig (tEl a) (tEl b)).
Proof.
  unfold_wk; intros iha ihb Δ ρ HΔ; cbn.
  econstructor.
  1: now eapply iha.
  eapply ihb with (ρ := wk_up _ ρ).
  now eapply wk_el_ctx.
Qed.

Lemma wk_tyeq_el_id Γ l a x y : WkTm Γ (U l) a -> WkTm Γ (tEl a) x ->
  WkTm Γ (tEl a) y -> WkTyEq Γ (tEl (cId a x y)) (tId (tEl a) x y).
Proof.
  unfold_wk; intros iha ihx ihy Δ ρ HΔ; cbn.
  econstructor.
  - now eapply iha.
  - now eapply ihx.
  - now eapply ihy.
Qed.

Lemma wk_tyeq_el_lift Γ l a : WkTm Γ (U l) a ->
  WkTyEq Γ (tEl (cLift a)) (tEl a).
Proof.
  unfold_wk; intros iha Δ ρ HΔ; cbn.
  econstructor; now eapply iha.
Qed.

(** ** Conversion of codes *)

Lemma wk_tmeq_cprod Γ l a a' b b' : WkTm Γ (U l) a -> WkTmEq Γ (U l) a a' ->
  WkTmEq (Γ,, tEl a) (U l) b b' -> WkTmEq Γ (U l) (cProd a b) (cProd a' b').
Proof.
  unfold_wk; intros iha iha' ihb Δ ρ HΔ; cbn.
  econstructor.
  1: now eapply iha.
  1: now eapply iha'.
  eapply ihb with (ρ := wk_up _ ρ).
  now eapply wk_el_ctx.
Qed.

Lemma wk_tmeq_csig Γ l a a' b b' : WkTm Γ (U l) a -> WkTmEq Γ (U l) a a' ->
  WkTmEq (Γ,, tEl a) (U l) b b' -> WkTmEq Γ (U l) (cSig a b) (cSig a' b').
Proof.
  unfold_wk; intros iha iha' ihb Δ ρ HΔ; cbn.
  econstructor.
  1: now eapply iha.
  1: now eapply iha'.
  eapply ihb with (ρ := wk_up _ ρ).
  now eapply wk_el_ctx.
Qed.

Lemma wk_tmeq_cid Γ l a a' x x' y y' : WkTmEq Γ (U l) a a' ->
  WkTmEq Γ (tEl a) x x' -> WkTmEq Γ (tEl a) y y' ->
  WkTmEq Γ (U l) (cId a x y) (cId a' x' y').
Proof.
  unfold_wk; intros iha ihx ihy Δ ρ HΔ; cbn.
  econstructor.
  - now eapply iha.
  - now eapply ihx.
  - now eapply ihy.
Qed.

Lemma wk_tmeq_clift Γ l a a' : WkTmEq Γ (U l) a a' ->
  WkTmEq Γ (U (S l)) (cLift a) (cLift a').
Proof.
  unfold_wk; intros iha Δ ρ HΔ; cbn.
  econstructor; now eapply iha.
Qed.

Lemma wk_tmeq_clift_prod Γ l a b : WkTm Γ (U l) a -> WkTm (Γ,, tEl a) (U l) b ->
  WkTmEq Γ (U (S l)) (cLift (cProd a b)) (cProd (cLift a) (cLift b)).
Proof.
  unfold_wk; intros iha ihb Δ ρ HΔ; cbn.
  econstructor.
  1: now eapply iha.
  eapply ihb with (ρ := wk_up _ ρ).
  now eapply wk_el_ctx.
Qed.

Lemma wk_tmeq_clift_sig Γ l a b : WkTm Γ (U l) a -> WkTm (Γ,, tEl a) (U l) b ->
  WkTmEq Γ (U (S l)) (cLift (cSig a b)) (cSig (cLift a) (cLift b)).
Proof.
  unfold_wk; intros iha ihb Δ ρ HΔ; cbn.
  econstructor.
  1: now eapply iha.
  eapply ihb with (ρ := wk_up _ ρ).
  now eapply wk_el_ctx.
Qed.

Lemma wk_tmeq_clift_id Γ l a x y : WkTm Γ (U l) a -> WkTm Γ (tEl a) x ->
  WkTm Γ (tEl a) y ->
  WkTmEq Γ (U (S l)) (cLift (cId a x y)) (cId (cLift a) x y).
Proof.
  unfold_wk; intros iha ihx ihy Δ ρ HΔ; cbn.
  econstructor.
  - now eapply iha.
  - now eapply ihx.
  - now eapply ihy.
Qed.
