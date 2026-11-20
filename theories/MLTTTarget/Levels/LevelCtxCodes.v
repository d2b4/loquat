(** The rules of D5-Lvl's universes, natural numbers, codes and type
    conversion, with a local context (part (l4a) of
    docs/plans/d5-levels.md), each D5's rule at the instance, as
    LevelCtxJudgments.v states the rules of Π and decoding: the universe
    and ℕ as types, zero and successor ([pwf_sort], [pwf_nat],
    [ptm_zero], [ptm_succ]); the codes of a universe, of ℕ and of Π,
    and a lift across a gap, each under its condition on levels at
    every assignment meeting the constraints ([ptm_cU], [ptm_cNat],
    [ptm_cProd], [ptm_lift]); conversion of types between terms with
    equal instances, symmetry, transitivity, and the congruences of Π
    and decoding ([pconv_inst], [pconv_sym], [pconv_trans],
    [pconv_prod], [pconv_el]); and decoding at those codes and a lift
    ([pconv_el_cU], [pconv_el_nat], [pconv_el_prod], [pconv_el_lift]).

    Source: Written here, following the scratch rules [pty_cU],
    [pty_cNat], [pty_cProd], [pty_lift] and [el_iter_lift] of the
    experiment docs/experiments/level-variables.md (batches 1 and 4),
    restated over a signature as LevelCtxJudgments.v's rules are.

    System: MLTTTarget. Layer: specification.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import DeclarativeTyping DeclarativeInstances.
From Loquat.MLTTTarget.TypingProperties Require Import Boundary.
From Loquat.MLTTTarget.TypingProperties Require WeakDeclarativeInstance.
From Loquat.MLTTTarget.LogicalRelation Require Reduction.
From Loquat.MLTTTarget.Levels Require Import LevelExpr LevelTerms LevelSig LevelCtx LevelCtxJudgments.
Import DeclarativeTypingData.

Local Ltac parts := intros ? ? Hin; cbn in Hin; rewrite ?in_app_iff in Hin;
  repeat match goal with H : _ \/ _ |- _ => destruct H end; eauto.

Local Ltac cov_l H := eapply covers_vincl; [exact H | apply vincl_ul].
Local Ltac cov_r H := eapply covers_vincl; [exact H | apply vincl_ur].
Local Ltac cov2 H1 H2 := intros ? ? Hin; cbn in Hin; apply in_app_or in Hin as [Hin | Hin];
  [apply vincl_ul, H1, Hin | apply vincl_ur, H2, Hin].

(** * Rules whose only premise is the context *)

(** A rule whose sides use no constant holds when D5's rule holds at
    every instance in any well-formed context. *)
Lemma pwf_of_ctx Σ C Γ A : PWfCtx Σ C Γ -> (forall s, uses s A = nil) ->
  (forall s, csat s C -> forall Δ κ, [|-[de] Δ] -> [Δ |-[de] pinst s κ A]) -> PWfType Σ C Γ A.
Proof.
  intros HΓ HA HJ s Hs; destruct (HΓ s Hs) as (Hu & V0 & HV0 & Hc0 & K).
  split; [exact Hu |]; split; [unfold uses_ok; rewrite HA; intros ? ? [] |].
  exists V0; split; [exact HV0 |]; split; [exact Hc0 |]; split; [unfold covers; rewrite HA; intros ? ? [] |].
  intros V HV Hv; destruct (K V HV Hv) as [J]; constructor; exact (HJ s Hs _ _ J).
Qed.

Lemma ptm_of_ctx Σ C Γ t A : PWfCtx Σ C Γ -> (forall s, uses s t = nil /\ uses s A = nil) ->
  (forall s, csat s C -> forall Δ κ, [|-[de] Δ] -> [Δ |-[de] pinst s κ t : pinst s κ A]) ->
  PTyping Σ C Γ t A.
Proof.
  intros HΓ Hn HJ s Hs; destruct (HΓ s Hs) as (Hu & V0 & HV0 & Hc0 & K); destruct (Hn s) as (Ht & HA).
  split; [exact Hu |]; split; [unfold uses_ok; rewrite Ht; intros ? ? [] |].
  split; [unfold uses_ok; rewrite HA; intros ? ? [] |].
  exists V0; split; [exact HV0 |]; split; [exact Hc0 |].
  split; [unfold covers; rewrite Ht; intros ? ? [] |]; split; [unfold covers; rewrite HA; intros ? ? [] |].
  intros V HV Hv; destruct (K V HV Hv) as [J]; constructor; exact (HJ s Hs _ _ J).
Qed.

Lemma pconv_of_ctx Σ C Γ A B : PWfCtx Σ C Γ -> (forall s, uses s A = nil /\ uses s B = nil) ->
  (forall s, csat s C -> forall Δ κ, [|-[de] Δ] -> [Δ |-[de] pinst s κ A ≅ pinst s κ B]) ->
  PConvType Σ C Γ A B.
Proof.
  intros HΓ Hn HJ s Hs; destruct (HΓ s Hs) as (Hu & V0 & HV0 & Hc0 & K); destruct (Hn s) as (HA & HB).
  split; [exact Hu |]; split; [unfold uses_ok; rewrite HA; intros ? ? [] |].
  split; [unfold uses_ok; rewrite HB; intros ? ? [] |].
  exists V0; split; [exact HV0 |]; split; [exact Hc0 |].
  split; [unfold covers; rewrite HA; intros ? ? [] |]; split; [unfold covers; rewrite HB; intros ? ? [] |].
  intros V HV Hv; destruct (K V HV Hv) as [J]; constructor; exact (HJ s Hs _ _ J).
Qed.

Lemma pwf_sort Σ C Γ e : PWfCtx Σ C Γ -> PWfType Σ C Γ (pSort e).
Proof. intros HΓ; apply pwf_of_ctx; [exact HΓ | reflexivity |]; intros ? ? ? ? HΔ; exact (wfTypeU HΔ). Qed.

Lemma pwf_nat Σ C Γ : PWfCtx Σ C Γ -> PWfType Σ C Γ pNat.
Proof. intros HΓ; apply pwf_of_ctx; [exact HΓ | reflexivity |]; intros ? ? ? ? HΔ; exact (wfTypeNat HΔ). Qed.

Lemma ptm_zero Σ C Γ : PWfCtx Σ C Γ -> PTyping Σ C Γ pZero pNat.
Proof. intros HΓ; apply ptm_of_ctx; [exact HΓ | split; reflexivity |]; intros ? ? ? ? HΔ; exact (wfTermZero HΔ). Qed.

(** The code of the universe [j] lives in the universe [e] when [j] is
    below [e] at every assignment meeting the constraints. *)
Lemma ptm_cU Σ C Γ e j : PWfCtx Σ C Γ -> (forall s, csat s C -> leval s j < leval s e) ->
  PTyping Σ C Γ (pcU e j) (pSort e).
Proof.
  intros HΓ Hj; apply ptm_of_ctx; [exact HΓ | split; reflexivity |].
  intros s Hs Δ κ HΔ; exact (wfTermcU HΔ (Hj s Hs)).
Qed.

Lemma ptm_cNat Σ C Γ e : PWfCtx Σ C Γ -> PTyping Σ C Γ (pcNat e) (pSort e).
Proof. intros HΓ; apply ptm_of_ctx; [exact HΓ | split; reflexivity |]; intros ? ? ? ? HΔ; exact (wfTermcNat HΔ). Qed.

Lemma pconv_el_cU Σ C Γ e j : PWfCtx Σ C Γ -> (forall s, csat s C -> leval s j < leval s e) ->
  PConvType Σ C Γ (pEl (pcU e j)) (pSort j).
Proof.
  intros HΓ Hj; apply pconv_of_ctx; [exact HΓ | split; reflexivity |].
  intros s Hs Δ κ HΔ; exact (TypeElU HΔ (Hj s Hs)).
Qed.

Lemma pconv_el_nat Σ C Γ e : PWfCtx Σ C Γ -> PConvType Σ C Γ (pEl (pcNat e)) pNat.
Proof. intros HΓ; apply pconv_of_ctx; [exact HΓ | split; reflexivity |]; intros ? ? ? ? HΔ; exact (TypeElNat HΔ). Qed.

(** * Rules with premises *)

Lemma ptm_succ Σ C Γ t : PTyping Σ C Γ t pNat -> PTyping Σ C Γ (pSucc t) pNat.
Proof.
  intros Ht s Hs; destruct (Ht s Hs) as (Hu & Hut & HuN & V0 & HV0 & Hc0 & Hct & HcN & K).
  split; [exact Hu |]; split; [exact Hut |]; split; [exact HuN |].
  exists V0; split; [exact HV0 |]; split; [exact Hc0 |]; split; [exact Hct |]; split; [exact HcN |].
  intros V HV Hv; destruct (K V HV Hv) as [J]; constructor; exact (wfTermSucc J).
Qed.

Lemma ptm_cProd Σ C Γ e a b : PTyping Σ C Γ a (pSort e) -> PTyping Σ C (pEl a :: Γ) b (pSort e) ->
  PTyping Σ C Γ (pcProd a b) (pSort e).
Proof.
  intros Ha Hb s Hs; destruct (Ha s Hs) as (Hu & Hua & HuU & V1 & HV1 & Hc1 & Hca & HcU & K1).
  destruct (Hb s Hs) as (_ & Hub & _ & V2 & HV2 & _ & Hcb & _ & K2).
  split; [exact Hu |]; split; [parts |]; split; [exact HuU |].
  exists (vunion V1 V2); split; [exact (uok_union _ _ _ HV1 HV2) |]; split; [intros D HD; cov_l (Hc1 _ HD) |].
  split; [cov2 Hca Hcb |]; split; [intros ? ? [] |].
  intros V HV Hv; destruct (K1 V HV (vincl_union_l _ _ _ Hv)) as [J1].
  destruct (K2 V HV (vincl_union_r _ _ _ Hv)) as [J2]; constructor; exact (wfTermcProd J1 J2).
Qed.

Lemma pconv_el_prod Σ C Γ e a b : PTyping Σ C Γ a (pSort e) -> PTyping Σ C (pEl a :: Γ) b (pSort e) ->
  PConvType Σ C Γ (pEl (pcProd a b)) (pProd (pEl a) (pEl b)).
Proof.
  intros Ha Hb s Hs; destruct (Ha s Hs) as (Hu & Hua & _ & V1 & HV1 & Hc1 & Hca & _ & K1).
  destruct (Hb s Hs) as (_ & Hub & _ & V2 & HV2 & _ & Hcb & _ & K2).
  split; [exact Hu |]; split; [parts |]; split; [parts |].
  exists (vunion V1 V2); split; [exact (uok_union _ _ _ HV1 HV2) |]; split; [intros D HD; cov_l (Hc1 _ HD) |].
  split; [cov2 Hca Hcb |]; split; [cov2 Hca Hcb |].
  intros V HV Hv; destruct (K1 V HV (vincl_union_l _ _ _ Hv)) as [J1].
  destruct (K2 V HV (vincl_union_r _ _ _ Hv)) as [J2]; constructor; exact (TypeElProd J1 J2).
Qed.

(** ** A lift across a gap *)

(** D5's lifts of a typed code are typed, at the declarative instance
    through the generic properties of its weak data, which share its
    typing. *)
Local Notation ty_lifts := (Reduction.ty_lifts
  (H := WeakDeclarativeInstance.WeakDeclarativeTypingProperties.DeclarativeTypingProperties)).

Lemma el_lifts Δ a l k : [Δ |-[de] a : U l] -> [Δ |-[de] tEl (lifts k a) ≅ tEl a].
Proof.
  intros J; induction k as [|k IH]; [exact (TypeRefl (wfTypeEl J)) |].
  exact (TypeTrans (TypeElLift (ty_lifts k J)) IH).
Qed.

(** A lift from [e1] to [e2] when [e1] is at most [e2] at every
    assignment meeting the constraints; at an instance it is
    [leval s e2 - leval s e1] lifts. *)
Lemma ptm_lift Σ C Γ e1 e2 a : (forall s, csat s C -> leval s e1 <= leval s e2) ->
  PTyping Σ C Γ a (pSort e1) -> PTyping Σ C Γ (pLift e1 e2 a) (pSort e2).
Proof.
  intros Hle Ha s Hs; destruct (Ha s Hs) as (Hu & Hua & _ & V0 & HV0 & Hc0 & Hca & _ & K).
  split; [exact Hu |]; split; [exact Hua |]; split; [intros ? ? [] |].
  exists V0; split; [exact HV0 |]; split; [exact Hc0 |]; split; [exact Hca |]; split; [intros ? ? [] |].
  intros V HV Hv; destruct (K V HV Hv) as [J]; constructor; cbn.
  pose proof (ty_lifts (leval s e2 - leval s e1) J) as J'.
  replace (leval s e2 - leval s e1 + leval s e1) with (leval s e2) in J' by (specialize (Hle s Hs); lia).
  exact J'.
Qed.

Lemma pconv_el_lift Σ C Γ e1 e2 a : PTyping Σ C Γ a (pSort e1) ->
  PConvType Σ C Γ (pEl (pLift e1 e2 a)) (pEl a).
Proof.
  intros Ha s Hs; destruct (Ha s Hs) as (Hu & Hua & _ & V0 & HV0 & Hc0 & Hca & _ & K).
  split; [exact Hu |]; split; [exact Hua |]; split; [exact Hua |].
  exists V0; split; [exact HV0 |]; split; [exact Hc0 |]; split; [exact Hca |]; split; [exact Hca |].
  intros V HV Hv; destruct (K V HV Hv) as [J]; constructor; exact (el_lifts _ _ _ _ J).
Qed.

(** * Conversion of types *)

(** Two types with equal uses and equal instances at every assignment
    meeting the constraints, such as two types whose levels are equal
    there, are convertible. *)
Lemma pconv_inst Σ C Γ A B : PWfType Σ C Γ A ->
  (forall s, csat s C -> uses s B = uses s A /\ forall κ, pinst s κ A = pinst s κ B) ->
  PConvType Σ C Γ A B.
Proof.
  intros HA HAB s Hs; destruct (HA s Hs) as (Hu & HuA & V0 & HV0 & Hc0 & HcA & K).
  destruct (HAB s Hs) as (Hus & Hi).
  split; [exact Hu |]; split; [exact HuA |]; split; [unfold uses_ok; rewrite Hus; exact HuA |].
  exists V0; split; [exact HV0 |]; split; [exact Hc0 |]; split; [exact HcA |].
  split; [unfold covers; rewrite Hus; exact HcA |].
  intros V HV Hv; destruct (K V HV Hv) as [J]; constructor; unfold iat; rewrite <- Hi; exact (TypeRefl J).
Qed.

Lemma pconv_sym Σ C Γ A B : PConvType Σ C Γ A B -> PConvType Σ C Γ B A.
Proof.
  intros HAB s Hs; destruct (HAB s Hs) as (Hu & HuA & HuB & V0 & HV0 & Hc0 & HcA & HcB & K).
  split; [exact Hu |]; split; [exact HuB |]; split; [exact HuA |].
  exists V0; split; [exact HV0 |]; split; [exact Hc0 |]; split; [exact HcB |]; split; [exact HcA |].
  intros V HV Hv; destruct (K V HV Hv) as [J]; constructor; exact (TypeSym J).
Qed.

Lemma pconv_trans Σ C Γ A B D : PConvType Σ C Γ A B -> PConvType Σ C Γ B D -> PConvType Σ C Γ A D.
Proof.
  intros HAB HBD s Hs; destruct (HAB s Hs) as (Hu & HuA & _ & V1 & HV1 & Hc1 & HcA & _ & K1).
  destruct (HBD s Hs) as (_ & _ & HuD & V2 & HV2 & _ & _ & HcD & K2).
  split; [exact Hu |]; split; [exact HuA |]; split; [exact HuD |].
  exists (vunion V1 V2); split; [exact (uok_union _ _ _ HV1 HV2) |]; split; [intros E HE; cov_l (Hc1 _ HE) |].
  split; [cov_l HcA |]; split; [cov_r HcD |].
  intros V HV Hv; destruct (K1 V HV (vincl_union_l _ _ _ Hv)) as [J1].
  destruct (K2 V HV (vincl_union_r _ _ _ Hv)) as [J2]; constructor; exact (TypeTrans J1 J2).
Qed.

Lemma pconv_prod Σ C Γ A A' B B' : PConvType Σ C Γ A A' -> PConvType Σ C (A :: Γ) B B' ->
  PConvType Σ C Γ (pProd A B) (pProd A' B').
Proof.
  intros HA HB s Hs; destruct (HA s Hs) as (Hu & HuA & HuA' & V1 & HV1 & Hc1 & HcA & HcA' & K1).
  destruct (HB s Hs) as (_ & HuB & HuB' & V2 & HV2 & _ & HcB & HcB' & K2).
  split; [exact Hu |]; split; [parts |]; split; [parts |].
  exists (vunion V1 V2); split; [exact (uok_union _ _ _ HV1 HV2) |]; split; [intros E HE; cov_l (Hc1 _ HE) |].
  split; [cov2 HcA HcB |]; split; [cov2 HcA' HcB' |].
  intros V HV Hv; destruct (K1 V HV (vincl_union_l _ _ _ Hv)) as [J1].
  destruct (K2 V HV (vincl_union_r _ _ _ Hv)) as [J2]; destruct (boundary_ty_conv_l J1) as [J0].
  constructor; exact (TypePiCong J0 J1 J2).
Qed.

Lemma pconv_el Σ C Γ a a' e : PConvTerm Σ C Γ a a' (pSort e) -> PConvType Σ C Γ (pEl a) (pEl a').
Proof.
  intros Ha s Hs; destruct (Ha s Hs) as (Hu & Hua & Hua' & _ & V0 & HV0 & Hc0 & Hca & Hca' & _ & K).
  split; [exact Hu |]; split; [exact Hua |]; split; [exact Hua' |].
  exists V0; split; [exact HV0 |]; split; [exact Hc0 |]; split; [exact Hca |]; split; [exact Hca' |].
  intros V HV Hv; destruct (K V HV Hv) as [J]; constructor; exact (TypeElCong J).
Qed.
