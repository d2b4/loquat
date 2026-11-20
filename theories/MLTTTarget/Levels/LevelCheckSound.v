(** Soundness of D5-Lvl's checker (part (l4b) of
    docs/plans/d5-levels.md), over a well-formed signature: each answer
    of LevelCheck.v's five functions, in a well-formed context, holds
    as the judgment of LevelCtxJudgments.v ([checker_sound]), each case
    by the rule of LevelCtxJudgments.v or LevelCtxCodes.v whose
    premises the function checked, so no inversion of a judgment is
    used. Types equal up to levels are convertible ([pconv_peqb]), and
    a code reduced by [pwh] is typed and decoded as the code is, by
    subject reduction (LevelReduction.v). A checked context is well
    formed and a checked judgment holds ([pcheck_sound]). Examples, by
    computation: Rocq's [up@{u v | u <= v}] checked against its type
    and refused under no constraints; its use at [u] and [max(u, v)]
    checked, and at [v] and [u] refused; and a variable of a lifted
    type, or of a type a function computes, used at the type itself.

    Source: Written here, following the scratch file `LevelReduce.v`
    of the experiment docs/experiments/level-variables.md (batch 5, its
    [qchecker_sound]), by the rules of LevelCtxJudgments.v and
    LevelCtxCodes.v in place of D5's at an instance.

    System: MLTTTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.LibLogRel Require Import Utils.
From Stdlib Require Import Lia.
From Loquat.MLTTTarget.Levels Require Import LevelExpr LevelEntail LevelTerms LevelTermSubst LevelSig
  LevelSigJudgments LevelCtx LevelCtxJudgments LevelCtxCodes LevelReduction LevelCheck.

(** * Equality up to levels, and reduced codes *)

Lemma ptm_peqb Σ C Γ t A A' : PTyping Σ C Γ t A -> peqb C A A' = true -> PTyping Σ C Γ t A'.
Proof.
  intros D H s Hs; destruct (peqb_inst _ _ _ H s Hs) as (Hu & Hi).
  destruct (D s Hs) as (Hg & Ht & HA & V0 & HV0 & Cg & Ct & CA & K).
  unfold uses_ok, covers in *; rewrite <- Hu.
  do 3 (split; [assumption |]); exists V0; do 4 (split; [assumption |]).
  intros V HV HVV; unfold iat; rewrite <- Hi; exact (K V HV HVV).
Qed.

Lemma pconv_peqb Σ C Γ A B B' : PConvType Σ C Γ A B -> peqb C B B' = true -> PConvType Σ C Γ A B'.
Proof.
  intros D H s Hs; destruct (peqb_inst _ _ _ H s Hs) as (Hu & Hi).
  destruct (D s Hs) as (Hg & HA & HB & V0 & HV0 & Cg & CA & CB & K).
  unfold uses_ok, covers in *; rewrite <- Hu.
  do 3 (split; [assumption |]); exists V0; do 4 (split; [assumption |]).
  intros V HV HVV; unfold iat; rewrite <- Hi; exact (K V HV HVV).
Qed.

Lemma ptm_sort_eq Σ C Γ a e e' : leqv C e e' = true -> PTyping Σ C Γ a (pSort e) -> PTyping Σ C Γ a (pSort e').
Proof. intros H D; exact (ptm_peqb _ _ _ _ (pSort e) (pSort e') D H). Qed.

Lemma pconv_refl Σ C Γ A : PWfType Σ C Γ A -> PConvType Σ C Γ A A.
Proof. intros W; apply pconv_inst; [exact W | intros s _; split; reflexivity]. Qed.

Lemma pcode_red Σ C Γ n a e : PTyping Σ C Γ a (pSort e) ->
  PTyping Σ C Γ (pwh n a) (pSort e) × PConvType Σ C Γ (pEl a) (pEl (pwh n a)).
Proof.
  intros D; split; [exact (psubject_reduction_raw _ _ _ _ _ _ D (pwh_red n a)) |].
  exact (pconv_el _ _ _ _ _ _ (psubject_reduction _ _ _ _ _ _ D (pwh_red n a))).
Qed.

(** * Soundness *)

Section Soundness.
Variables (Σ : psig) (C : list cstr) (HΣ : PWfSig Σ).

Lemma pdecode_ne_sound n rec Γ a e T' : PTyping Σ C Γ a (pSort e) ->
  (forall a' T', PTyping Σ C Γ a' (pSort e) -> rec a' = Some T' -> PConvType Σ C Γ (pEl a') T') ->
  pdecode_ne n rec a = Some T' -> PConvType Σ C Γ (pEl a) T'.
Proof.
  intros Da Hrec E; unfold pdecode_ne in E.
  destruct (pcode_red _ _ _ n _ _ Da) as (Da' & Hel).
  destruct (pwh n a) eqn:Ew; try (injection E as <-; exact Hel);
    exact (pconv_trans _ _ _ _ _ _ Hel (Hrec _ _ Da' E)).
Qed.

Definition SInfer n := forall Γ t R, PWfCtx Σ C Γ -> pinfer Σ C n Γ t = Some R -> PTyping Σ C Γ t R.
Definition SWty n := forall Γ T T', PWfCtx Σ C Γ -> pwty Σ C n Γ T = Some T' ->
  PWfType Σ C Γ T × PConvType Σ C Γ T T'.
Definition SDecode n := forall Γ a e T', PWfCtx Σ C Γ -> PTyping Σ C Γ a (pSort e) ->
  pdecode Σ C n Γ a = Some T' -> PConvType Σ C Γ (pEl a) T'.
Definition SCheck n := forall Γ t R, PWfCtx Σ C Γ -> pcheck Σ C n Γ t R = true -> PTyping Σ C Γ t R.
Definition SCode n := forall Γ a e, PWfCtx Σ C Γ -> pcode Σ C n Γ a = Some e -> PTyping Σ C Γ a (pSort e).

(** Case on the outermost [match] or [if] of an answer, the cases that
    give none discarded. *)
Local Ltac some H := lazymatch type of H with
  | context [match ?x with _ => _ end] => let E := fresh "E" in destruct x eqn:E; try discriminate H
  end.

Theorem checker_sound n : SInfer n × SWty n × SDecode n × SCheck n × SCode n.
Proof.
  induction n as [|n IH].
  { refine (_, (_, (_, (_, _)))); unfold SInfer, SWty, SDecode, SCheck, SCode; intros;
      match goal with E : _ = _ |- _ => cbn in E; discriminate end. }
  destruct IH as (Hi & Hw & Hd & Hc & Hk).
  assert (Hpi : SInfer (S n)).
  { intros Γ t R HG E; destruct t; cbn in E; try discriminate.
    - lazymatch type of E with option_map _ ?x = _ => destruct x eqn:E0; [|discriminate] end.
      injection E as <-; exact (ptm_var _ _ _ _ _ HG E0).
    - some E; some E; injection E as <-.
      exact (ptm_const _ _ _ _ _ _ HΣ E0 (lentails_dec_sound _ _ _ E1) HG).
    - some E; some E; injection E as <-; destruct (Hw _ _ _ HG E0) as (W & _).
      exact (ptm_lam _ _ _ _ _ _ W (Hi _ _ _ (pwf_cons _ _ _ _ HG W) E1)).
    - some E; some E; some E; some E; injection E as <-.
      destruct (Hw _ _ _ HG E1) as (_ & Cv).
      exact (ptm_app _ _ _ _ _ _ _ (ptm_conv _ _ _ _ _ _ (Hi _ _ _ HG E0) Cv) (Hc _ _ _ HG E3)).
    - injection E as <-; exact (ptm_zero _ _ _ HG).
    - some E; injection E as <-; exact (ptm_succ _ _ _ _ (Hc _ _ _ HG E0)).
    - some E; injection E as <-; apply ptm_cU; [exact HG |].
      intros s Hs; pose proof (entails_split_sound _ _ _ _ E0 s Hs); lia.
    - injection E as <-; exact (ptm_cNat _ _ _ _ HG).
    - some E; some E; some E; injection E as <-; pose proof (Hk _ _ _ HG E0) as Da.
      pose proof (pwf_cons _ _ _ _ HG (pwf_el _ _ _ _ _ Da)) as HG'.
      exact (ptm_cProd _ _ _ _ _ _ Da (ptm_sort_eq _ _ _ _ _ _ (leqv_sym _ _ _ E2) (Hk _ _ _ HG' E1))).
    - some E; some E; apply andb_prop in E1 as (E1 & E2); injection E as <-.
      apply ptm_lift; [intros s Hs; pose proof (entails_split_sound _ _ _ _ E2 s Hs); lia |].
      exact (ptm_sort_eq _ _ _ _ _ _ E1 (Hk _ _ _ HG E0)). }
  assert (Hpk : SCode (S n)).
  { intros Γ a e HG E; cbn in E; some E; some E; some E; injection E as <-.
    destruct (Hw _ _ _ HG E1) as (_ & Cv); exact (ptm_conv _ _ _ _ _ _ (Hi _ _ _ HG E0) Cv). }
  assert (Hpd : SDecode (S n)).
  { intros Γ a e T' HG Da E; destruct a; cbn in E;
      try exact (pdecode_ne_sound n _ _ _ _ _ Da (fun a' T'' Da' => Hd _ _ _ _ HG Da') E).
    - some E; injection E as <-; apply pconv_el_cU; [exact HG |].
      intros s Hs; pose proof (entails_split_sound _ _ _ _ E0 s Hs); lia.
    - injection E as <-; exact (pconv_el_nat _ _ _ _ HG).
    - some E; some E; some E; some E; some E; injection E as <-.
      pose proof (Hk _ _ _ HG E0) as Da1; pose proof (pwf_cons _ _ _ _ HG (pwf_el _ _ _ _ _ Da1)) as HG'.
      pose proof (ptm_sort_eq _ _ _ _ _ _ (leqv_sym _ _ _ E2) (Hk _ _ _ HG' E1)) as Db.
      destruct (Hw _ _ _ HG E3) as (_ & CA); destruct (Hw _ _ _ HG' E4) as (_ & CB).
      exact (pconv_trans _ _ _ _ _ _ (pconv_el_prod _ _ _ _ _ _ Da1 Db) (pconv_prod _ _ _ _ _ _ _ CA CB)).
    - some E; some E; pose proof (ptm_sort_eq _ _ _ _ _ _ E1 (Hk _ _ _ HG E0)) as Da1.
      destruct (Hw _ _ _ HG E) as (_ & CA).
      exact (pconv_trans _ _ _ _ _ _ (pconv_el_lift _ _ _ _ _ _ Da1) CA). }
  assert (Hpw : SWty (S n)).
  { intros Γ T T' HG E; destruct T; cbn in E; try discriminate.
    - injection E as <-; pose proof (pwf_sort _ _ _ e HG) as W; exact (W, pconv_refl _ _ _ _ W).
    - some E; some E; injection E as <-; destruct (Hw _ _ _ HG E0) as (WA & CA).
      destruct (Hw _ _ _ (pwf_cons _ _ _ _ HG WA) E1) as (WB & CB).
      exact (pwf_prod _ _ _ _ _ WA WB, pconv_prod _ _ _ _ _ _ _ CA CB).
    - injection E as <-; pose proof (pwf_nat _ _ _ HG) as W; exact (W, pconv_refl _ _ _ _ W).
    - some E; pose proof (Hk _ _ _ HG E0) as Da.
      exact (pwf_el _ _ _ _ _ Da, Hd _ _ _ _ HG Da E). }
  assert (Hpc : SCheck (S n)).
  { intros Γ t R HG E; cbn in E; some E; some E; some E.
    destruct (Hw _ _ _ HG E1) as (_ & CA); destruct (Hw _ _ _ HG E2) as (_ & CB).
    exact (ptm_conv _ _ _ _ _ _ (Hi _ _ _ HG E0) (pconv_trans _ _ _ _ _ _ (pconv_peqb _ _ _ _ _ _ CB E)
      (pconv_sym _ _ _ _ _ CA))). }
  exact (Hpi, (Hpw, (Hpd, (Hpc, Hpk)))).
Qed.

Lemma pwctx_sound n Γ : pwctx Σ C n Γ = true -> PWfCtx Σ C Γ.
Proof.
  induction Γ as [|A Γ IH]; cbn; intros H; [exact (pwf_nil _ _ HΣ) |].
  apply andb_prop in H as (H1 & H2); destruct (pwty Σ C n Γ A) as [A'|] eqn:E; [|discriminate].
  pose proof (IH H1) as HG; exact (pwf_cons _ _ _ _ HG (fst (fst (snd (checker_sound n)) _ _ _ HG E))).
Qed.

Theorem pcheck_sound n Γ t A : pwctx Σ C n Γ = true -> pcheck Σ C n Γ t A = true -> PTyping Σ C Γ t A.
Proof. intros HG E; exact (fst (snd (snd (snd (checker_sound n)))) _ _ _ (pwctx_sound _ _ HG) E). Qed.

End Soundness.

(** * Examples, by computation *)

(** Rocq's [up@{u v | u <= v} (A : Type@{u}) : Type@{v} := A], a lift
    of a code of [U u] into [U v]. *)
Definition upT : pterm := pProd (pSort (LVar 0)) (pSort (LVar 1)).
Definition upB : pterm := pLambda (pSort (LVar 0)) (pLift (LVar 0) (LVar 1) (pRel 0)).
Definition sigUp : psig := cons (PDef (cons (CLe (LVar 0) (LVar 1)) nil) upT upB) nil.

Example up_checked : pcheck nil (cons (CLe (LVar 0) (LVar 1)) nil) 10 nil upB upT = true.
Proof. vm_compute; reflexivity. Qed.

Example up_refused : pcheck nil nil 10 nil upB upT = false.
Proof. vm_compute; reflexivity. Qed.

(** [up] used at [u] and [max(u, v)] under no constraints, and refused
    at [v] and [u]. *)
Example up_at_max : pcheck sigUp nil 10 nil (pConst 0 (cons (LVar 0) (cons (LMax (LVar 0) (LVar 1)) nil)))
  (pProd (pSort (LVar 0)) (pSort (LMax (LVar 0) (LVar 1)))) = true.
Proof. vm_compute; reflexivity. Qed.

Example up_swapped_refused : pinfer sigUp nil 10 nil (pConst 0 (cons (LVar 1) (cons (LVar 0) nil))) = None.
Proof. vm_compute; reflexivity. Qed.

(** A variable of [El] of [T@{u}] lifted to [v], used at [El T@{u}]. *)
Example lifted_var : PTyping sigT (cons (CLe (LVar 0) (LVar 1)) nil)
  (cons (pEl (pLift (LVar 0) (LVar 1) Tu)) nil) (pRel 0) (pren (Nat.add 1) (pEl Tu)).
Proof. apply (pcheck_sound _ _ sigT_wf 10); vm_compute; reflexivity. Qed.

(** A variable of [El ((λ a. a) T@{u})], used at [El T@{u}]: the code
    is reduced before it is decoded. *)
Example beta_var : PTyping sigT nil
  (cons (pEl (pApp (pLambda (pSort (LVar 0)) (pRel 0)) Tu)) nil) (pRel 0) (pren (Nat.add 1) (pEl Tu)).
Proof. apply (pcheck_sound _ _ sigT_wf 10); vm_compute; reflexivity. Qed.
