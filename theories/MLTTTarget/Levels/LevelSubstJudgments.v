(** Level substitution of D5-Lvl's judgments with a local context
    (part (l3c1) of docs/plans/d5-levels.md, Stab): a judgment under
    constraints [C] holds, its context and terms substituted by a level
    substitution [th], under any constraints [C'] whose every
    satisfying assignment, composed with [th], satisfies [C]
    ([pwf_ctx_lsub], [pwf_ty_lsub], [ptm_lsub], [pconv_ty_lsub],
    [pconv_tm_lsub]). The instance of a substituted term at an
    assignment is the term's at the composed assignment
    ([pctx_plsub], [iat_plsub]), and so are its uses, so the judgment
    at an assignment of [C'] is the given one at the composed
    assignment, with the same lists of uses.

    Source: Written here, on LevelCtxJudgments.v; the experiment
    docs/experiments/level-variables.md derives level substitution from
    the instance at the composed assignment in the same way.

    System: MLTTTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import DeclarativeTyping.
From Loquat.MLTTTarget.Levels Require Import LevelExpr LevelTerms LevelSig LevelCtx LevelCtxJudgments.

(** * The instance and the uses of a substituted term *)

Lemma pctx_plsub s th κ Γ : pctx s κ (map (plsub th) Γ) = pctx (lcomp s th) κ Γ.
Proof. induction Γ as [|A Γ IH]; cbn; [reflexivity |]; now rewrite length_map, pinst_plsub, IH. Qed.

Lemma ictx_plsub Σ V s th Γ : ictx Σ V s (map (plsub th) Γ) = ictx Σ V (lcomp s th) Γ.
Proof. unfold ictx; now rewrite pctx_plsub. Qed.

Lemma iat_plsub Σ V s th Γ t : iat Σ V s (map (plsub th) Γ) (plsub th t) = iat Σ V (lcomp s th) Γ t.
Proof. unfold iat; now rewrite length_map, pinst_plsub. Qed.

Lemma uses_ok_plsub Σ s th t : uses_ok Σ s (plsub th t) <-> uses_ok Σ (lcomp s th) t.
Proof. unfold uses_ok; now rewrite uses_plsub. Qed.

Lemma covers_plsub s V th t : covers s V (plsub th t) <-> covers (lcomp s th) V t.
Proof. unfold covers; now rewrite uses_plsub. Qed.

Lemma ctx_uses_ok_plsub Σ s th Γ : ctx_uses_ok Σ (lcomp s th) Γ -> ctx_uses_ok Σ s (map (plsub th) Γ).
Proof. intros H A HA; apply in_map_iff in HA as (B & <- & HB); apply uses_ok_plsub, H, HB. Qed.

Lemma ctx_covers_plsub s V th Γ : ctx_covers (lcomp s th) V Γ -> ctx_covers s V (map (plsub th) Γ).
Proof. intros H A HA; apply in_map_iff in HA as (B & <- & HB); apply covers_plsub, H, HB. Qed.

(** * The judgments, substituted *)

Section Lsub.
  Context (Σ : psig) (C C' : list cstr) (th : nat -> lvl).
  (** Every assignment of [C'], composed with [th], satisfies [C]. *)
  Context (Hth : forall s, csat s C' -> csat (lcomp s th) C).

  Theorem pwf_ctx_lsub Γ : PWfCtx Σ C Γ -> PWfCtx Σ C' (map (plsub th) Γ).
  Proof.
    intros H s Hs; destruct (H _ (Hth s Hs)) as (Hu & V0 & HV0 & Hc0 & K).
    split; [now apply ctx_uses_ok_plsub |]; exists V0; split; [exact HV0 |].
    split; [now apply ctx_covers_plsub |]; intros V HV Hv; rewrite ictx_plsub; exact (K V HV Hv).
  Qed.

  Theorem pwf_ty_lsub Γ A : PWfType Σ C Γ A -> PWfType Σ C' (map (plsub th) Γ) (plsub th A).
  Proof.
    intros H s Hs; destruct (H _ (Hth s Hs)) as (Hu & HuA & V0 & HV0 & Hc0 & HcA & K).
    split; [now apply ctx_uses_ok_plsub |]; split; [now apply uses_ok_plsub |].
    exists V0; split; [exact HV0 |]; split; [now apply ctx_covers_plsub |]; split; [now apply covers_plsub |].
    intros V HV Hv; rewrite ictx_plsub, iat_plsub; exact (K V HV Hv).
  Qed.

  Theorem ptm_lsub Γ t A : PTyping Σ C Γ t A -> PTyping Σ C' (map (plsub th) Γ) (plsub th t) (plsub th A).
  Proof.
    intros H s Hs; destruct (H _ (Hth s Hs)) as (Hu & Hut & HuA & V0 & HV0 & Hc0 & Hct & HcA & K).
    split; [now apply ctx_uses_ok_plsub |]; split; [now apply uses_ok_plsub |]; split; [now apply uses_ok_plsub |].
    exists V0; split; [exact HV0 |]; split; [now apply ctx_covers_plsub |].
    split; [now apply covers_plsub |]; split; [now apply covers_plsub |].
    intros V HV Hv; rewrite ictx_plsub, !iat_plsub; exact (K V HV Hv).
  Qed.

  Theorem pconv_ty_lsub Γ A B : PConvType Σ C Γ A B ->
    PConvType Σ C' (map (plsub th) Γ) (plsub th A) (plsub th B).
  Proof.
    intros H s Hs; destruct (H _ (Hth s Hs)) as (Hu & HuA & HuB & V0 & HV0 & Hc0 & HcA & HcB & K).
    split; [now apply ctx_uses_ok_plsub |]; split; [now apply uses_ok_plsub |]; split; [now apply uses_ok_plsub |].
    exists V0; split; [exact HV0 |]; split; [now apply ctx_covers_plsub |].
    split; [now apply covers_plsub |]; split; [now apply covers_plsub |].
    intros V HV Hv; rewrite ictx_plsub, !iat_plsub; exact (K V HV Hv).
  Qed.

  Theorem pconv_tm_lsub Γ t u A : PConvTerm Σ C Γ t u A ->
    PConvTerm Σ C' (map (plsub th) Γ) (plsub th t) (plsub th u) (plsub th A).
  Proof.
    intros H s Hs; destruct (H _ (Hth s Hs)) as (Hu & Hut & Huu & HuA & V0 & HV0 & Hc0 & Hct & Hcu & HcA & K).
    split; [now apply ctx_uses_ok_plsub |]; split; [now apply uses_ok_plsub |].
    split; [now apply uses_ok_plsub |]; split; [now apply uses_ok_plsub |].
    exists V0; split; [exact HV0 |]; split; [now apply ctx_covers_plsub |].
    split; [now apply covers_plsub |]; split; [now apply covers_plsub |]; split; [now apply covers_plsub |].
    intros V HV Hv; rewrite ictx_plsub, !iat_plsub; exact (K V HV Hv).
  Qed.
End Lsub.
