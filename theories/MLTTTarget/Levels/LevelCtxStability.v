(** Weakening and substitution of D5-Lvl's judgments with a local
    context (part (l3c1) of docs/plans/d5-levels.md, Stab): a judgment
    holds, its terms shifted, in its context extended by a well-formed
    type ([pwf_ty_wk], [ptm_wk], [pconv_ty_wk], [pconv_tm_wk]); a
    judgment in a context ending in [A] holds, its last variable
    substituted by a term of [A] ([pwf_ty_subst1], [ptm_subst1],
    [pconv_ty_subst1], [pconv_tm_subst1]). Each is D5's at the
    instance, at the union of the two judgments' lists of uses: the
    instance of a shifted term is the instance shifted
    ([LevelTermSubst.pinst_pren_shift]), and that of a substituted term
    the instance substituted ([LevelTermSubst.pinst_psubst1]).

    Source: Written here, on LevelCtxJudgments.v, D5's weakening
    (D5-Sig's [wk_shift_all], Signature/Stability.v) and D5's
    substitution of one term ([typing_subst1],
    TypingProperties/Substitution.v).

    System: MLTTTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import DeclarativeTyping DeclarativeInstances.
From Loquat.MLTTTarget.TypingProperties Require Import DeclarativeBoundaries Substitution.
From Loquat.MLTTTarget.Signature Require Import Stability.
From Loquat.MLTTTarget.Levels Require Import LevelExpr LevelTerms LevelTermSubst LevelSig LevelCtx LevelCtxJudgments.
Import DeclarativeTypingData.

Local Ltac cov_l H := eapply covers_vincl; [exact H | apply vincl_ul].
Local Ltac cov_r H := eapply covers_vincl; [exact H | apply vincl_ur].

(** * Weakening by one type *)

Section Weakening.
  Context (Σ : psig) (C : list cstr) (Γ : list pterm) (B : pterm) (HB : PWfType Σ C Γ B).

  (** The uses and the instance of a shifted term. *)
  Local Lemma uses_ok_wk s t : uses_ok Σ s t -> uses_ok Σ s (pren S t).
  Proof. unfold uses_ok; now rewrite uses_pren. Qed.

  Local Lemma covers_wk s V V' t : covers s V t -> vincl V V' -> covers s V' (pren S t).
  Proof. intros H Hv; unfold covers; rewrite uses_pren; exact (covers_vincl _ _ _ _ H Hv). Qed.

  Local Lemma iat_wk V s t : iat Σ V s (B :: Γ) (pren S t) = (iat Σ V s Γ t)⟨↑⟩.
  Proof. unfold iat; cbn [length]; apply pinst_pren_shift. Qed.

  (** The extended context, its uses, covering and instance. *)
  Local Lemma ext_parts s : csat s C -> ctx_uses_ok Σ s (B :: Γ) /\
    exists V1, uok Σ V1 /\ ctx_covers s V1 (B :: Γ) /\
      forall V, uok Σ V -> vincl V1 V -> inhabited ([ |-[ de ] ictx Σ V s (B :: Γ) ]).
  Proof.
    intros Hs; destruct (HB s Hs) as (Hu & HuB & V1 & HV1 & Hc1 & HcB & K1).
    split; [intros D [<- | HD]; [exact HuB | exact (Hu _ HD)] |].
    exists V1; split; [exact HV1 |]; split; [intros D [<- | HD]; [exact HcB | exact (Hc1 _ HD)] |].
    intros V HV Hv; destruct (K1 V HV Hv) as [J]; constructor; exact (concons (boundary_ty_ctx J) J).
  Qed.

  Theorem pwf_ty_wk A : PWfType Σ C Γ A -> PWfType Σ C (B :: Γ) (pren S A).
  Proof.
    intros HA s Hs; destruct (ext_parts s Hs) as (Hu & V1 & HV1 & Hc1 & K1).
    destruct (HA s Hs) as (_ & HuA & V2 & HV2 & _ & HcA & K2).
    split; [exact Hu |]; split; [now apply uses_ok_wk |].
    exists (vunion V1 V2); split; [exact (uok_union _ _ _ HV1 HV2) |]; split; [intros D HD; cov_l (Hc1 _ HD) |].
    split; [exact (covers_wk _ _ _ _ HcA (vincl_ur _ _)) |].
    intros V HV Hv; destruct (K1 V HV (vincl_union_l _ _ _ Hv)) as [J1].
    destruct (K2 V HV (vincl_union_r _ _ _ Hv)) as [J2]; constructor; rewrite iat_wk.
    exact (fst (wk_shift_all J1) _ J2).
  Qed.

  Theorem ptm_wk t A : PTyping Σ C Γ t A -> PTyping Σ C (B :: Γ) (pren S t) (pren S A).
  Proof.
    intros Ht s Hs; destruct (ext_parts s Hs) as (Hu & V1 & HV1 & Hc1 & K1).
    destruct (Ht s Hs) as (_ & Hut & HuA & V2 & HV2 & _ & Hct & HcA & K2).
    split; [exact Hu |]; split; [now apply uses_ok_wk |]; split; [now apply uses_ok_wk |].
    exists (vunion V1 V2); split; [exact (uok_union _ _ _ HV1 HV2) |]; split; [intros D HD; cov_l (Hc1 _ HD) |].
    split; [exact (covers_wk _ _ _ _ Hct (vincl_ur _ _)) |]; split; [exact (covers_wk _ _ _ _ HcA (vincl_ur _ _)) |].
    intros V HV Hv; destruct (K1 V HV (vincl_union_l _ _ _ Hv)) as [J1].
    destruct (K2 V HV (vincl_union_r _ _ _ Hv)) as [J2]; constructor; rewrite !iat_wk.
    exact (fst (snd (wk_shift_all J1)) _ _ J2).
  Qed.

  Theorem pconv_ty_wk A A' : PConvType Σ C Γ A A' -> PConvType Σ C (B :: Γ) (pren S A) (pren S A').
  Proof.
    intros HA s Hs; destruct (ext_parts s Hs) as (Hu & V1 & HV1 & Hc1 & K1).
    destruct (HA s Hs) as (_ & HuA & HuA' & V2 & HV2 & _ & HcA & HcA' & K2).
    split; [exact Hu |]; split; [now apply uses_ok_wk |]; split; [now apply uses_ok_wk |].
    exists (vunion V1 V2); split; [exact (uok_union _ _ _ HV1 HV2) |]; split; [intros D HD; cov_l (Hc1 _ HD) |].
    split; [exact (covers_wk _ _ _ _ HcA (vincl_ur _ _)) |]; split; [exact (covers_wk _ _ _ _ HcA' (vincl_ur _ _)) |].
    intros V HV Hv; destruct (K1 V HV (vincl_union_l _ _ _ Hv)) as [J1].
    destruct (K2 V HV (vincl_union_r _ _ _ Hv)) as [J2]; constructor; rewrite !iat_wk.
    exact (fst (snd (snd (wk_shift_all J1))) _ _ J2).
  Qed.

  Theorem pconv_tm_wk t u A : PConvTerm Σ C Γ t u A ->
    PConvTerm Σ C (B :: Γ) (pren S t) (pren S u) (pren S A).
  Proof.
    intros Ht s Hs; destruct (ext_parts s Hs) as (Hu & V1 & HV1 & Hc1 & K1).
    destruct (Ht s Hs) as (_ & Hut & Huu & HuA & V2 & HV2 & _ & Hct & Hcu & HcA & K2).
    split; [exact Hu |]; split; [now apply uses_ok_wk |]; split; [now apply uses_ok_wk |].
    split; [now apply uses_ok_wk |].
    exists (vunion V1 V2); split; [exact (uok_union _ _ _ HV1 HV2) |]; split; [intros D HD; cov_l (Hc1 _ HD) |].
    split; [exact (covers_wk _ _ _ _ Hct (vincl_ur _ _)) |]; split; [exact (covers_wk _ _ _ _ Hcu (vincl_ur _ _)) |].
    split; [exact (covers_wk _ _ _ _ HcA (vincl_ur _ _)) |].
    intros V HV Hv; destruct (K1 V HV (vincl_union_l _ _ _ Hv)) as [J1].
    destruct (K2 V HV (vincl_union_r _ _ _ Hv)) as [J2]; constructor; rewrite !iat_wk.
    exact (snd (snd (snd (wk_shift_all J1))) _ _ _ J2).
  Qed.
End Weakening.

(** * Substitution of the last variable *)

Section Substitution.
  Context (Σ : psig) (C : list cstr) (Γ : list pterm) (A a : pterm) (Ha : PTyping Σ C Γ a A).

  (** The uses and the instance of a substituted term. *)
  Local Lemma uses_ok_subst1 s t : uses_ok Σ s t -> uses_ok Σ s a -> uses_ok Σ s (psubst1 a t).
  Proof. intros Ht Hu c ls Hin; destruct (uses_psubst1 _ _ _ _ Hin) as [Hin' | Hin']; auto. Qed.

  Local Lemma covers_subst1 s V1 V2 t : covers s V1 t -> covers s V2 a -> covers s (vunion V1 V2) (psubst1 a t).
  Proof.
    intros Ht Hu c ls Hin; destruct (uses_psubst1 _ _ _ _ Hin) as [Hin' | Hin'];
      [apply vincl_ul, Ht, Hin' | apply vincl_ur, Hu, Hin'].
  Qed.

  Local Lemma iat_subst1 V s t : iat Σ V s Γ (psubst1 a t) = (iat Σ V s (A :: Γ) t)[(iat Σ V s Γ a)..].
  Proof. unfold iat; apply pinst_psubst1. Qed.

  Theorem pwf_ty_subst1 B : PWfType Σ C (A :: Γ) B -> PWfType Σ C Γ (psubst1 a B).
  Proof.
    intros HB s Hs; destruct (HB s Hs) as (_ & HuB & V1 & HV1 & _ & HcB & K1).
    destruct (Ha s Hs) as (Hu & Hua & _ & V2 & HV2 & Hc2 & Hca & _ & K2).
    split; [exact Hu |]; split; [now apply uses_ok_subst1 |].
    exists (vunion V1 V2); split; [exact (uok_union _ _ _ HV1 HV2) |]; split; [intros D HD; cov_r (Hc2 _ HD) |].
    split; [now apply covers_subst1 |].
    intros V HV Hv; destruct (K1 V HV (vincl_union_l _ _ _ Hv)) as [J1].
    destruct (K2 V HV (vincl_union_r _ _ _ Hv)) as [J2]; constructor; rewrite iat_subst1.
    exact (fst (typing_subst1 _ _ _ J2) _ J1).
  Qed.

  Theorem ptm_subst1 t B : PTyping Σ C (A :: Γ) t B -> PTyping Σ C Γ (psubst1 a t) (psubst1 a B).
  Proof.
    intros Ht s Hs; destruct (Ht s Hs) as (_ & Hut & HuB & V1 & HV1 & _ & Hct & HcB & K1).
    destruct (Ha s Hs) as (Hu & Hua & _ & V2 & HV2 & Hc2 & Hca & _ & K2).
    split; [exact Hu |]; split; [now apply uses_ok_subst1 |]; split; [now apply uses_ok_subst1 |].
    exists (vunion V1 V2); split; [exact (uok_union _ _ _ HV1 HV2) |]; split; [intros D HD; cov_r (Hc2 _ HD) |].
    split; [now apply covers_subst1 |]; split; [now apply covers_subst1 |].
    intros V HV Hv; destruct (K1 V HV (vincl_union_l _ _ _ Hv)) as [J1].
    destruct (K2 V HV (vincl_union_r _ _ _ Hv)) as [J2]; constructor; rewrite !iat_subst1.
    exact (fst (snd (typing_subst1 _ _ _ J2)) _ _ J1).
  Qed.

  Theorem pconv_ty_subst1 B B' : PConvType Σ C (A :: Γ) B B' -> PConvType Σ C Γ (psubst1 a B) (psubst1 a B').
  Proof.
    intros HB s Hs; destruct (HB s Hs) as (_ & HuB & HuB' & V1 & HV1 & _ & HcB & HcB' & K1).
    destruct (Ha s Hs) as (Hu & Hua & _ & V2 & HV2 & Hc2 & Hca & _ & K2).
    split; [exact Hu |]; split; [now apply uses_ok_subst1 |]; split; [now apply uses_ok_subst1 |].
    exists (vunion V1 V2); split; [exact (uok_union _ _ _ HV1 HV2) |]; split; [intros D HD; cov_r (Hc2 _ HD) |].
    split; [now apply covers_subst1 |]; split; [now apply covers_subst1 |].
    intros V HV Hv; destruct (K1 V HV (vincl_union_l _ _ _ Hv)) as [J1].
    destruct (K2 V HV (vincl_union_r _ _ _ Hv)) as [J2]; constructor; rewrite !iat_subst1.
    exact (fst (snd (snd (typing_subst1 _ _ _ J2))) _ _ J1).
  Qed.

  Theorem pconv_tm_subst1 t u B : PConvTerm Σ C (A :: Γ) t u B ->
    PConvTerm Σ C Γ (psubst1 a t) (psubst1 a u) (psubst1 a B).
  Proof.
    intros Ht s Hs; destruct (Ht s Hs) as (_ & Hut & Huu & HuB & V1 & HV1 & _ & Hct & Hcu & HcB & K1).
    destruct (Ha s Hs) as (Hu & Hua & _ & V2 & HV2 & Hc2 & Hca & _ & K2).
    split; [exact Hu |]; split; [now apply uses_ok_subst1 |]; split; [now apply uses_ok_subst1 |].
    split; [now apply uses_ok_subst1 |].
    exists (vunion V1 V2); split; [exact (uok_union _ _ _ HV1 HV2) |]; split; [intros D HD; cov_r (Hc2 _ HD) |].
    split; [now apply covers_subst1 |]; split; [now apply covers_subst1 |]; split; [now apply covers_subst1 |].
    intros V HV Hv; destruct (K1 V HV (vincl_union_l _ _ _ Hv)) as [J1].
    destruct (K2 V HV (vincl_union_r _ _ _ Hv)) as [J2]; constructor; rewrite !iat_subst1.
    exact (snd (snd (snd (typing_subst1 _ _ _ J2))) _ _ _ J1).
  Qed.
End Substitution.
