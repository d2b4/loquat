(** Weakening of D5-Lvl's signature by a declaration (part (l3c2) of
    docs/plans/d5-levels.md, Stab): a judgment with a local context over
    [Σ] holds over [e :: Σ], when that signature is well formed, its
    context and terms with their constants shifted by one
    ([pwf_ctx_sig_wk], [pwf_ty_sig_wk], [ptm_sig_wk], [pconv_ty_sig_wk],
    [pconv_tm_sig_wk]), for a context and terms whose variables are
    local ([ctx_closed], [pclosed]). At a list of uses of [e :: Σ], its
    instance is the one of [Σ] at the list's tail, weakened in the
    middle, past the local context, by the elaborated axioms of [e]'s
    uses. Example: the identity on [T@{u}] past a second axiom.

    Source: Written here, following the scratch file `LevelSig.v` of
    the experiment docs/experiments/level-variables.md (batch 2), whose
    [psig_wk] weakens the judgments with no local context, for closed
    terms, by D5-Sig's weakening past several declarations; here, with
    a local context, by D5's weakening in the middle of the context.

    System: MLTTTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import DeclarativeTyping DeclarativeInstances.
From Loquat.MLTTTarget.TypingProperties Require Import DeclarativeBoundaries.
From Loquat.MLTTTarget.Signature Require Import Judgments Properties.
From Loquat.MLTTTarget.Levels Require Import LevelExpr LevelTerms LevelConstRen LevelSig LevelSigJudgments
  LevelCtx LevelCtxJudgments LevelMidWeakening.
Import DeclarativeTypingData.

(** * The instance past a declaration's uses *)

(** A constant of [Σ], past the uses of [e]. *)
Lemma kel_cons_S e Σ us V k :
  (forall m, sig_subst (ientries e (kappa V) us ++ isig Σ V) (length us + m) = (sig_subst (isig Σ V) m)⟨Nat.add k⟩) ->
  forall c ls, kel (cons e Σ) (cons us V) (S c) ls = (kel Σ V c ls)⟨Nat.add k⟩.
Proof. intros Hs c ls; unfold kel, kappa; cbn; apply Hs. Qed.

Lemma iat_sig_wk e Σ us V s Γ k t :
  (forall c ls, kel (cons e Σ) (cons us V) (S c) ls = (kel Σ V c ls)⟨Nat.add k⟩) ->
  pclosed (length Γ) t ->
  iat (cons e Σ) (cons us V) s (map (pcren S) Γ) (pcren S t) = (iat Σ V s Γ t)⟨mid (length Γ) k⟩.
Proof.
  intros Hk Hc; unfold iat; rewrite length_map, pinst_pcren.
  rewrite (pinst_kren s _ (mid (length Γ) k) (length Γ) t Hc (fun m Hm => mid_lt _ _ _ Hm)).
  apply pinst_ext; [reflexivity |]; intros c ls; unfold kren.
  rewrite !kn_ren, Hk, !renRen_term; apply extRen_term; intros m; unfold funcomp.
  symmetry; apply mid_add.
Qed.

(** A local context whose types have only local variables. *)
Fixpoint ctx_closed (Γ : list pterm) : Prop :=
  match Γ with nil => True | cons A Γ' => pclosed (length Γ') A /\ ctx_closed Γ' end.

Lemma length_pctx s κ Γ : length (pctx s κ Γ) = length Γ.
Proof. induction Γ; cbn; congruence. Qed.

Lemma pctx_sig_wk e Σ us V s k Γ :
  (forall c ls, kel (cons e Σ) (cons us V) (S c) ls = (kel Σ V c ls)⟨Nat.add k⟩) -> ctx_closed Γ ->
  pctx s (kel (cons e Σ) (cons us V)) (map (pcren S) Γ) = ctx_mid k (pctx s (kel Σ V) Γ).
Proof.
  intros Hk; induction Γ as [|A Γ IH]; cbn; intros Hc; [reflexivity |].
  destruct Hc as (HcA & Hc); rewrite (IH Hc), length_pctx; f_equal.
  exact (iat_sig_wk e Σ us V s Γ k A Hk HcA).
Qed.

(** * The judgments *)

Section SigWeakening.
  Context (e : pentry) (Σ : psig) (HΣ : PWfSig (cons e Σ)).

  Local Lemma uses_ok_cren s t : uses_ok Σ s t -> uses_ok (cons e Σ) s (pcren S t).
  Proof.
    intros Hu c ls Hin; rewrite uses_pcren, in_map_iff in Hin.
    destruct Hin as ([c' ls'] & [= <- <-] & Hin); exact (Hu _ _ Hin).
  Qed.

  Local Lemma covers_cren s V t : covers s V t -> covers s (cons nil V) (pcren S t).
  Proof.
    intros Hc c ls Hin; rewrite uses_pcren, in_map_iff in Hin.
    destruct Hin as ([c' ls'] & [= <- <-] & Hin); exact (Hc _ _ Hin).
  Qed.

  Local Lemma ctx_uses_ok_cren s Γ : ctx_uses_ok Σ s Γ -> ctx_uses_ok (cons e Σ) s (map (pcren S) Γ).
  Proof. intros Hu A HA; apply in_map_iff in HA as (A' & <- & HA); exact (uses_ok_cren _ _ (Hu _ HA)). Qed.

  Local Lemma ctx_covers_cren s V Γ : ctx_covers s V Γ -> ctx_covers s (cons nil V) (map (pcren S) Γ).
  Proof. intros Hc A HA; apply in_map_iff in HA as (A' & <- & HA); exact (covers_cren _ _ _ (Hc _ HA)). Qed.

  Local Lemma uok_cons_nil V : uok Σ V -> uok (cons e Σ) (cons nil V).
  Proof. intros HV; split; [exact HV | intros ? []]. Qed.

  Local Lemma vincl_cons_inv V0 us V : vincl (cons nil V0) (cons us V) -> vincl V0 V.
  Proof. intros H c ls Hin; exact (H (S c) ls Hin). Qed.

  (** At an instance, the judgments of the extended signature. *)
  Local Lemma wk_inst us V s Γ : WfSig (ientries e (kappa V) us ++ isig Σ V) -> ctx_closed Γ -> [|-[de] ictx Σ V s Γ] ->
    [|-[de] ictx (cons e Σ) (cons us V) s (map (pcren S) Γ)] ×
    (forall A, pclosed (length Γ) A -> [ictx Σ V s Γ |-[de] iat Σ V s Γ A] ->
      [ictx (cons e Σ) (cons us V) s (map (pcren S) Γ) |-[de] iat (cons e Σ) (cons us V) s (map (pcren S) Γ) (pcren S A)]) ×
    (forall t A, pclosed (length Γ) t -> pclosed (length Γ) A -> [ictx Σ V s Γ |-[de] iat Σ V s Γ t : iat Σ V s Γ A] ->
      [ictx (cons e Σ) (cons us V) s (map (pcren S) Γ) |-[de] iat (cons e Σ) (cons us V) s (map (pcren S) Γ) (pcren S t)
        : iat (cons e Σ) (cons us V) s (map (pcren S) Γ) (pcren S A)]) ×
    (forall A B, pclosed (length Γ) A -> pclosed (length Γ) B -> [ictx Σ V s Γ |-[de] iat Σ V s Γ A ≅ iat Σ V s Γ B] ->
      [ictx (cons e Σ) (cons us V) s (map (pcren S) Γ) |-[de] iat (cons e Σ) (cons us V) s (map (pcren S) Γ) (pcren S A)
        ≅ iat (cons e Σ) (cons us V) s (map (pcren S) Γ) (pcren S B)]) ×
    (forall t u A, pclosed (length Γ) t -> pclosed (length Γ) u -> pclosed (length Γ) A ->
      [ictx Σ V s Γ |-[de] iat Σ V s Γ t ≅ iat Σ V s Γ u : iat Σ V s Γ A] ->
      [ictx (cons e Σ) (cons us V) s (map (pcren S) Γ) |-[de] iat (cons e Σ) (cons us V) s (map (pcren S) Γ) (pcren S t)
        ≅ iat (cons e Σ) (cons us V) s (map (pcren S) Γ) (pcren S u) : iat (cons e Σ) (cons us V) s (map (pcren S) Γ) (pcren S A)]).
  Proof.
    intros W Hc HΓ.
    destruct (sig_app_ctx (ientries e (kappa V) us) (isig Σ V)) as [X [HX Hs]].
    rewrite ientries_length in Hs; pose proof (kel_cons_S e Σ us V _ Hs) as Hk.
    pose proof (wf_sig_ctx W) as HW; rewrite HX in HW.
    unfold ictx in *; cbn [isig]; rewrite (pctx_sig_wk _ _ _ _ _ _ _ Hk Hc), HX.
    destruct (wk_mid_all _ _ _ HW HΓ) as (H0 & H1 & H2 & H3 & H4); rewrite length_pctx in H1, H2, H3, H4.
    repeat split; [exact H0 | ..]; intros; rewrite !(iat_sig_wk e Σ us V s Γ _ _ Hk) by assumption; auto.
  Qed.

  (** A list of uses of the extended signature containing [nil :: V0]
      is one of [Σ] containing [V0], after the new declaration's uses. *)
  Local Ltac at_inst K := let us := fresh "us" in let V := fresh "V" in let HV := fresh "HV" in
    let Hv := fresh "Hv" in let W := fresh "W" in let J := fresh "J" in
    intros [|us V] HV Hv; [cbn in HV; contradiction |];
    destruct (isig_wf _ _ HΣ HV) as [W]; cbn [isig] in W;
    destruct (K V (proj1 HV) (vincl_cons_inv _ _ _ Hv)) as [J]; constructor.

  Theorem pwf_ctx_sig_wk C Γ : ctx_closed Γ -> PWfCtx Σ C Γ -> PWfCtx (cons e Σ) C (map (pcren S) Γ).
  Proof.
    intros Hc H s Hs; destruct (H s Hs) as (Hu & V0 & HV0 & Hc0 & K).
    split; [now apply ctx_uses_ok_cren |].
    exists (cons nil V0); split; [now apply uok_cons_nil |]; split; [now apply ctx_covers_cren |].
    at_inst K; exact (fst (wk_inst _ _ _ _ W Hc J)).
  Qed.

  Theorem pwf_ty_sig_wk C Γ A : ctx_closed Γ -> pclosed (length Γ) A ->
    PWfType Σ C Γ A -> PWfType (cons e Σ) C (map (pcren S) Γ) (pcren S A).
  Proof.
    intros Hc HcA H s Hs; destruct (H s Hs) as (Hu & HuA & V0 & HV0 & Hc0 & HcA0 & K).
    split; [now apply ctx_uses_ok_cren |]; split; [now apply uses_ok_cren |].
    exists (cons nil V0); split; [now apply uok_cons_nil |]; split; [now apply ctx_covers_cren |].
    split; [now apply covers_cren |].
    at_inst K; exact (fst (snd (wk_inst _ _ _ _ W Hc (boundary_ty_ctx J))) _ HcA J).
  Qed.

  Theorem ptm_sig_wk C Γ t A : ctx_closed Γ -> pclosed (length Γ) t -> pclosed (length Γ) A ->
    PTyping Σ C Γ t A -> PTyping (cons e Σ) C (map (pcren S) Γ) (pcren S t) (pcren S A).
  Proof.
    intros Hc Hct HcA H s Hs; destruct (H s Hs) as (Hu & Hut & HuA & V0 & HV0 & Hc0 & Hct0 & HcA0 & K).
    split; [now apply ctx_uses_ok_cren |]; split; [now apply uses_ok_cren |]; split; [now apply uses_ok_cren |].
    exists (cons nil V0); split; [now apply uok_cons_nil |]; split; [now apply ctx_covers_cren |].
    split; [now apply covers_cren |]; split; [now apply covers_cren |].
    at_inst K; exact (fst (snd (snd (wk_inst _ _ _ _ W Hc (boundary_tm_ctx J)))) _ _ Hct HcA J).
  Qed.

  Theorem pconv_ty_sig_wk C Γ A B : ctx_closed Γ -> pclosed (length Γ) A -> pclosed (length Γ) B ->
    PConvType Σ C Γ A B -> PConvType (cons e Σ) C (map (pcren S) Γ) (pcren S A) (pcren S B).
  Proof.
    intros Hc HcA HcB H s Hs; destruct (H s Hs) as (Hu & HuA & HuB & V0 & HV0 & Hc0 & HcA0 & HcB0 & K).
    split; [now apply ctx_uses_ok_cren |]; split; [now apply uses_ok_cren |]; split; [now apply uses_ok_cren |].
    exists (cons nil V0); split; [now apply uok_cons_nil |]; split; [now apply ctx_covers_cren |].
    split; [now apply covers_cren |]; split; [now apply covers_cren |].
    at_inst K; exact (fst (snd (snd (snd (wk_inst _ _ _ _ W Hc (boundary_ty_conv_ctx J))))) _ _ HcA HcB J).
  Qed.

  Theorem pconv_tm_sig_wk C Γ t u A : ctx_closed Γ -> pclosed (length Γ) t -> pclosed (length Γ) u ->
    pclosed (length Γ) A -> PConvTerm Σ C Γ t u A ->
    PConvTerm (cons e Σ) C (map (pcren S) Γ) (pcren S t) (pcren S u) (pcren S A).
  Proof.
    intros Hc Hct Hcu HcA H s Hs.
    destruct (H s Hs) as (Hu & Hut & Huu & HuA & V0 & HV0 & Hc0 & Hct0 & Hcu0 & HcA0 & K).
    split; [now apply ctx_uses_ok_cren |]; split; [now apply uses_ok_cren |].
    split; [now apply uses_ok_cren |]; split; [now apply uses_ok_cren |].
    exists (cons nil V0); split; [now apply uok_cons_nil |]; split; [now apply ctx_covers_cren |].
    split; [now apply covers_cren |]; split; [now apply covers_cren |]; split; [now apply covers_cren |].
    at_inst K; exact (snd (snd (snd (snd (wk_inst _ _ _ _ W Hc (boundary_tm_conv_ctx J))))) _ _ _ Hct Hcu HcA J).
  Qed.

End SigWeakening.

(** * Example: the identity on [T@{u}] past a second axiom *)

(** [sigT] with a second axiom [T'@{u} : U u] after [T]. *)
Definition sigT2 : psig := cons (PAx nil (pSort (LVar 0))) sigT.

Lemma sigT2_wf : PWfSig sigT2.
Proof.
  constructor; [exact sigT_wf | exact I |].
  intros s _; split; [intros c ls [] |].
  intros V HV _; destruct (isig_wf _ _ sigT_wf HV) as [W]; constructor; unfold SigWfType; cbn.
  apply wfTypeU, (wf_sig_ctx W).
Qed.

(** [T] is now the constant 1. *)
Example id_Tu_wk : PTyping sigT2 nil nil
  (pLambda (pEl (pConst 1 (cons (LVar 0) nil))) (pRel 0))
  (pProd (pEl (pConst 1 (cons (LVar 0) nil))) (pEl (pConst 1 (cons (LVar 0) nil)))).
Proof. refine (ptm_sig_wk _ _ sigT2_wf nil nil _ _ I _ _ id_Tu); cbn; auto. Qed.
