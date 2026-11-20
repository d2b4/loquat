(** The judgments of D5-Lvl with a local context (part (l3b) of
    docs/plans/d5-levels.md): a judgment holds when, at every assignment
    meeting its constraints, its uses and its context's meet their
    declarations' constraints, and some list of uses that fits the
    signature covers them such that D5's judgment of the instance, after
    the signature's elaborated context (LevelCtx.v), holds at every
    fitting list containing that one ([PWfCtx], [PWfType], [PTyping],
    [PConvType], [PConvTerm]). Premises meet at the union of their lists,
    so a rule's premise may mention constants its conclusion does not.
    The rules of contexts ([pwf_nil], [pwf_cons]), variables
    ([ptm_var]), Π, λ and application ([pwf_prod], [ptm_lam],
    [ptm_app], the last by the instance commuting with substitution in
    the presence of constants), decoding ([pwf_el]) and conversion
    ([ptm_conv]); a closed typing with no local context, as
    LevelSigJudgments.v states it, holds in every well-formed context
    ([psig_in_ctx]), so a constant has its declared type there
    ([ptm_const]). Example: the identity on [T@{u}] ([id_Tu]).

    Source: Written here, on LevelCtx.v and LevelSigJudgments.v; the
    scratch files of the experiment docs/experiments/level-variables.md
    stop before local contexts.

    System: MLTTTarget. Layer: specification.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import DeclarativeTyping DeclarativeInstances.
From Loquat.MLTTTarget.TypingProperties Require Import DeclarativeProperties.
From Loquat.MLTTTarget.Signature Require Import Properties.
From Loquat.MLTTTarget.Levels Require Import LevelExpr LevelTerms LevelTermSubst LevelConstRen LevelSig LevelSigJudgments
  LevelCtx.
Import DeclarativeTypingData.

(** * Judgments with a local context *)

(** The uses of a context's types. *)
Definition ctx_uses_ok (Σ : psig) (s : nat -> nat) (Γ : list pterm) : Prop :=
  forall A, In A Γ -> uses_ok Σ s A.

Definition ctx_covers (s : nat -> nat) (V : puses) (Γ : list pterm) : Prop :=
  forall A, In A Γ -> covers s V A.

(** A judgment holds when, at every assignment meeting the constraints,
    its uses meet their declarations' constraints, and some list of uses
    that fits the signature covers it, such that D5's judgment of its
    instance holds at every fitting list containing that one. *)
Definition PWfCtx (Σ : psig) (C : list cstr) (Γ : list pterm) : Type :=
  forall s, csat s C -> ctx_uses_ok Σ s Γ /\
    exists V0, uok Σ V0 /\ ctx_covers s V0 Γ /\
      forall V, uok Σ V -> vincl V0 V -> inhabited ([ |-[ de ] ictx Σ V s Γ ]).

Definition PWfType (Σ : psig) (C : list cstr) (Γ : list pterm) (A : pterm) : Type :=
  forall s, csat s C -> ctx_uses_ok Σ s Γ /\ uses_ok Σ s A /\
    exists V0, uok Σ V0 /\ ctx_covers s V0 Γ /\ covers s V0 A /\
      forall V, uok Σ V -> vincl V0 V -> inhabited ([ ictx Σ V s Γ |-[ de ] iat Σ V s Γ A ]).

Definition PTyping (Σ : psig) (C : list cstr) (Γ : list pterm) (t A : pterm) : Type :=
  forall s, csat s C -> ctx_uses_ok Σ s Γ /\ uses_ok Σ s t /\ uses_ok Σ s A /\
    exists V0, uok Σ V0 /\ ctx_covers s V0 Γ /\ covers s V0 t /\ covers s V0 A /\
      forall V, uok Σ V -> vincl V0 V -> inhabited ([ ictx Σ V s Γ |-[ de ] iat Σ V s Γ t : iat Σ V s Γ A ]).

Definition PConvType (Σ : psig) (C : list cstr) (Γ : list pterm) (A B : pterm) : Type :=
  forall s, csat s C -> ctx_uses_ok Σ s Γ /\ uses_ok Σ s A /\ uses_ok Σ s B /\
    exists V0, uok Σ V0 /\ ctx_covers s V0 Γ /\ covers s V0 A /\ covers s V0 B /\
      forall V, uok Σ V -> vincl V0 V -> inhabited ([ ictx Σ V s Γ |-[ de ] iat Σ V s Γ A ≅ iat Σ V s Γ B ]).

Definition PConvTerm (Σ : psig) (C : list cstr) (Γ : list pterm) (t u A : pterm) : Type :=
  forall s, csat s C -> ctx_uses_ok Σ s Γ /\ uses_ok Σ s t /\ uses_ok Σ s u /\ uses_ok Σ s A /\
    exists V0, uok Σ V0 /\ ctx_covers s V0 Γ /\ covers s V0 t /\ covers s V0 u /\ covers s V0 A /\
      forall V, uok Σ V -> vincl V0 V ->
        inhabited ([ ictx Σ V s Γ |-[ de ] iat Σ V s Γ t ≅ iat Σ V s Γ u : iat Σ V s Γ A ]).
(** * The rules *)

(** Uses and covering of a term built from parts. *)
Local Ltac parts := intros ? ? Hin; cbn in Hin; rewrite ?in_app_iff in Hin;
  repeat match goal with H : _ \/ _ |- _ => destruct H end; eauto.

Local Ltac cov_l H := eapply covers_vincl; [exact H | apply vincl_ul].
Local Ltac cov_r H := eapply covers_vincl; [exact H | apply vincl_ur].
Local Ltac cov2 H1 H2 := intros ? ? Hin; cbn in Hin; apply in_app_or in Hin as [Hin | Hin];
  [apply vincl_ul, H1, Hin | apply vincl_ur, H2, Hin].

Lemma pwf_nil Σ C : PWfSig Σ -> PWfCtx Σ C nil.
Proof.
  intros HΣ s Hs; split; [intros ? [] |].
  destruct (ufrom_fits Σ nil HΣ (fun c ls (H : In (c, ls) nil) => match H with end)) as (HV0 & _).
  exists (ufrom Σ nil); split; [exact HV0 | split; [intros ? [] |]].
  intros V HV _; destruct (isig_wf _ _ HΣ HV) as [HW]; constructor; exact (wf_sig_ctx HW).
Qed.

Lemma pwf_cons Σ C Γ A : PWfCtx Σ C Γ -> PWfType Σ C Γ A -> PWfCtx Σ C (A :: Γ).
Proof.
  intros HΓ HA s Hs; destruct (HΓ s Hs) as (Hu & V1 & HV1 & Hc1 & K1).
  destruct (HA s Hs) as (_ & HuA & V2 & HV2 & _ & HcA & K2).
  split; [intros B [<- | HB]; auto |].
  exists (vunion V1 V2); split; [exact (uok_union _ _ _ HV1 HV2) |]; split.
  - intros B [<- | HB]; [cov_r HcA | cov_l (Hc1 _ HB)].
  - intros V HV Hv; destruct (K1 V HV (vincl_union_l _ _ _ Hv)) as [J1].
    destruct (K2 V HV (vincl_union_r _ _ _ Hv)) as [J2]; constructor; exact (concons J1 J2).
Qed.

(** The variable [n] has the [n]-th type of the context, past the
    variables after it. *)
Lemma ptm_var Σ C Γ n A : PWfCtx Σ C Γ -> nth_error Γ n = Some A ->
  PTyping Σ C Γ (pRel n) (pren (Nat.add (S n)) A).
Proof.
  intros HΓ Hn s Hs; destruct (HΓ s Hs) as (Hu & V0 & HV0 & Hc0 & K).
  pose proof (nth_error_In _ _ Hn) as HA.
  split; [exact Hu |]; split; [intros ? ? [] |]; split; [unfold uses_ok; rewrite uses_pren; exact (Hu _ HA) |].
  exists V0; split; [exact HV0 |]; split; [exact Hc0 |]; split; [intros ? ? [] |].
  split; [unfold covers; rewrite uses_pren; exact (Hc0 _ HA) |].
  intros V HV Hv; destruct (K V HV Hv) as [J]; constructor; unfold iat, ictx.
  pose proof (proj1 (nth_error_Some Γ n) ltac:(congruence)) as Hlt.
  erewrite pinst_pren; [apply wfVar; [exact J | apply in_pctx, Hn] |].
  intros c ls; rewrite !kn_ren, renRen_term; apply extRen_term; intros m; cbn; unfold funcomp; lia.
Qed.

Lemma pwf_prod Σ C Γ A B : PWfType Σ C Γ A -> PWfType Σ C (A :: Γ) B -> PWfType Σ C Γ (pProd A B).
Proof.
  intros HA HB s Hs; destruct (HA s Hs) as (Hu & HuA & V1 & HV1 & Hc1 & HcA & K1).
  destruct (HB s Hs) as (_ & HuB & V2 & HV2 & _ & HcB & K2).
  split; [exact Hu |]; split; [parts |].
  exists (vunion V1 V2); split; [exact (uok_union _ _ _ HV1 HV2) |]; split; [intros D HD; cov_l (Hc1 _ HD) |].
  split; [cov2 HcA HcB |].
  intros V HV Hv; destruct (K1 V HV (vincl_union_l _ _ _ Hv)) as [J1].
  destruct (K2 V HV (vincl_union_r _ _ _ Hv)) as [J2]; constructor; exact (wfTypeProd J1 J2).
Qed.

Lemma ptm_lam Σ C Γ A B t : PWfType Σ C Γ A -> PTyping Σ C (A :: Γ) t B ->
  PTyping Σ C Γ (pLambda A t) (pProd A B).
Proof.
  intros HA Ht s Hs; destruct (HA s Hs) as (Hu & HuA & V1 & HV1 & Hc1 & HcA & K1).
  destruct (Ht s Hs) as (_ & Hut & HuB & V2 & HV2 & _ & Hct & HcB & K2).
  split; [exact Hu |]; split; [parts |]; split; [parts |].
  exists (vunion V1 V2); split; [exact (uok_union _ _ _ HV1 HV2) |]; split; [intros D HD; cov_l (Hc1 _ HD) |].
  split; [cov2 HcA Hct |]; split; [cov2 HcA HcB |].
  intros V HV Hv; destruct (K1 V HV (vincl_union_l _ _ _ Hv)) as [J1].
  destruct (K2 V HV (vincl_union_r _ _ _ Hv)) as [J2]; constructor; exact (wfTermLam J1 J2).
Qed.

Lemma ptm_app Σ C Γ f a A B : PTyping Σ C Γ f (pProd A B) -> PTyping Σ C Γ a A ->
  PTyping Σ C Γ (pApp f a) (psubst1 a B).
Proof.
  intros Hf Ha s Hs; destruct (Hf s Hs) as (Hu & Huf & HuP & V1 & HV1 & Hc1 & Hcf & HcP & K1).
  destruct (Ha s Hs) as (_ & Hua & _ & V2 & HV2 & _ & Hca & _ & K2).
  split; [exact Hu |]; split; [parts |].
  split; [intros c ls Hin; destruct (uses_psubst1 _ _ _ _ Hin) as [Hin' | Hin']; eauto;
    apply HuP; cbn; apply in_or_app; auto |].
  exists (vunion V1 V2); split; [exact (uok_union _ _ _ HV1 HV2) |]; split; [intros D HD; cov_l (Hc1 _ HD) |].
  split; [cov2 Hcf Hca |].
  split; [intros c ls Hin; destruct (uses_psubst1 _ _ _ _ Hin) as [Hin' | Hin'];
    [apply vincl_ul, HcP; cbn; apply in_or_app; auto | apply vincl_ur, Hca, Hin'] |].
  intros V HV Hv; destruct (K1 V HV (vincl_union_l _ _ _ Hv)) as [J1].
  destruct (K2 V HV (vincl_union_r _ _ _ Hv)) as [J2]; constructor.
  unfold iat; rewrite pinst_psubst1; exact (wfTermApp J1 J2).
Qed.

(** A code of a universe decodes to a type. *)
Lemma pwf_el Σ C Γ a e : PTyping Σ C Γ a (pSort e) -> PWfType Σ C Γ (pEl a).
Proof.
  intros Ha s Hs; destruct (Ha s Hs) as (Hu & Hua & _ & V0 & HV0 & Hc0 & Hca & _ & K).
  split; [exact Hu |]; split; [exact Hua |].
  exists V0; split; [exact HV0 |]; split; [exact Hc0 |]; split; [exact Hca |].
  intros V HV Hv; destruct (K V HV Hv) as [J]; constructor; exact (wfTypeEl J).
Qed.

Lemma ptm_conv Σ C Γ t A B : PTyping Σ C Γ t A -> PConvType Σ C Γ A B -> PTyping Σ C Γ t B.
Proof.
  intros Ht HAB s Hs; destruct (Ht s Hs) as (Hu & Hut & _ & V1 & HV1 & Hc1 & Hct & _ & K1).
  destruct (HAB s Hs) as (_ & _ & HuB & V2 & HV2 & _ & _ & HcB & K2).
  split; [exact Hu |]; split; [exact Hut |]; split; [exact HuB |].
  exists (vunion V1 V2); split; [exact (uok_union _ _ _ HV1 HV2) |]; split; [intros D HD; cov_l (Hc1 _ HD) |].
  split; [cov_l Hct |]; split; [cov_r HcB |].
  intros V HV Hv; destruct (K1 V HV (vincl_union_l _ _ _ Hv)) as [J1].
  destruct (K2 V HV (vincl_union_r _ _ _ Hv)) as [J2]; constructor; exact (wfTermConv J1 J2).
Qed.

(** * Judgments with no local context, in any context *)

(** A closed typing over the signature holds in every well-formed local
    context, past its variables. *)
Theorem psig_in_ctx Σ C Γ t A : PWfSig Σ -> pclosed 0 t -> pclosed 0 A ->
  PSigTyping Σ C t A -> PWfCtx Σ C Γ -> PTyping Σ C Γ t A.
Proof.
  intros HΣ Hct HcA Ht HΓ s Hs; destruct (Ht s Hs) as (Hut & HuA & K1).
  destruct (HΓ s Hs) as (Hu & V1 & HV1 & Hc1 & K2).
  destruct (fits_exist Σ s t A HΣ Hut HuA) as (V2 & HV2 & Hct2 & HcA2).
  split; [exact Hu |]; split; [exact Hut |]; split; [exact HuA |].
  exists (vunion V1 V2); split; [exact (uok_union _ _ _ HV1 HV2) |]; split; [intros D HD; cov_l (Hc1 _ HD) |].
  split; [cov_r Hct2 |]; split; [cov_r HcA2 |].
  intros V HV Hv; destruct (K2 V HV (vincl_union_l _ _ _ Hv)) as [J2].
  destruct (K1 V HV (covers_vincl _ _ _ _ (covers_vincl _ _ _ _ Hct2 (vincl_ur V1 V2)) Hv)
    (covers_vincl _ _ _ _ (covers_vincl _ _ _ _ HcA2 (vincl_ur V1 V2)) Hv)) as [J1].
  constructor; unfold iat, ictx; rewrite !pinst_kn, !pinst_kel by assumption.
  apply wk_pctx; [exact J2 | exact J1].
Qed.

(** The rule of a constant, in a local context. *)
Corollary ptm_const Σ C Γ c e es : PWfSig Σ -> nth_error Σ c = Some e ->
  (forall s, csat s C -> csat (lcomp s (tupl es)) (ecstr e)) -> PWfCtx Σ C Γ ->
  PTyping Σ C Γ (pConst c es) (pcren (Nat.add (S c)) (plsub (tupl es) (etype e))).
Proof.
  intros HΣ Hn Hes HΓ; apply psig_in_ctx; [exact HΣ | exact I | | exact (psig_const _ _ _ _ _ HΣ Hn Hes) | exact HΓ].
  apply pclosed_pcren, pclosed_plsub; destruct (pwf_nth _ _ _ HΣ Hn) as (He & _).
  destruct e; [exact He | exact (proj1 He)].
Qed.

(** * Example: the identity on [T@{u}] *)

(** [T@{u}], the axiom of LevelSigJudgments.v's [sigT] at a level variable. *)
Definition Tu : pterm := pConst 0 (cons (LVar 0) nil).

Example id_Tu : PTyping sigT nil nil (pLambda (pEl Tu) (pRel 0)) (pProd (pEl Tu) (pEl Tu)).
Proof.
  assert (HT : PTyping sigT nil nil Tu (pSort (LVar 0))).
  { exact (ptm_const sigT nil nil 0 _ (cons (LVar 0) nil) sigT_wf eq_refl
      (fun s _ c H => match H with end) (pwf_nil _ _ sigT_wf)). }
  pose proof (pwf_el _ _ _ _ _ HT) as HE.
  apply ptm_lam; [exact HE |].
  exact (ptm_var _ _ _ 0 _ (pwf_cons _ _ _ _ (pwf_nil _ _ sigT_wf) HE) eq_refl).
Qed.
