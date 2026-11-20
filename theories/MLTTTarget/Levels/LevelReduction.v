(** Subject reduction for D5-Lvl (part (l3c3) of
    docs/plans/d5-levels.md). Weak-head reduction of D5-Lvl's terms
    ([PRed], [PRedStar]): β, the eliminators' steps at a constructor,
    decoding at a code former, and the congruences at the head, each of
    which needs no condition on levels; its instance at every
    assignment, under any constants, is D5's untyped reduction
    ([pred_inst], [pred_star_inst]), since an instance commutes with
    substitution, and a reduct uses no constant at levels its redex does
    not ([pred_star_uses]). So a typed term is convertible, at its type,
    to each of its reducts, and a type to each of its reducts
    ([psubject_reduction], [psubject_reduction_type]), by D5's subject
    reduction at each instance. Every reduction of D5 from an instance,
    a lift's steps across its gap among them, is subject reduction
    there too ([psubject_reduction_inst]). Example: [(λ x. x) x] at
    [T@{u}] and its reduct [x] ([beta_Tu]).

    Source: Written here, following the scratch file [LevelReduce.v] of
    the experiment docs/experiments/level-variables.md (batch 5), whose
    weak-head β-reduction by fuel ([pwh], [pwh_red]) is D5's reduction
    at every instance. Differences: a relation over all of D5-Lvl's
    formers rather than β alone by fuel, and judgments with a local
    context, as LevelCtxJudgments.v states them.

    System: MLTTTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import DeclarativeTyping DeclarativeInstances.
From Loquat.MLTTTarget.TypingProperties Require Import Boundary SubjectReductionSteps.
From Loquat.MLTTTarget.Levels Require Import LevelExpr LevelTerms LevelTermSubst LevelSig LevelSigJudgments
  LevelCtx LevelCtxJudgments.
Import DeclarativeTypingData.

(** * Weak-head reduction of D5-Lvl's terms *)

(** The steps of D5's [OneRedAlg] whose instance needs no condition on
    levels. A lift's own steps are left out: at an instance, a lift
    across a gap of zero is no lift, so whether [pLift e1 e2 a] steps
    at its head depends on the assignment. *)
Inductive PRed : pterm -> pterm -> Type :=
  | pBRed {A a t} : PRed (pApp (pLambda A t) a) (psubst1 a t)
  | pappSubst {t u a} : PRed t u -> PRed (pApp t a) (pApp u a)
  | pnatElimSubst {P hz hs n n'} : PRed n n' -> PRed (pNatElim P hz hs n) (pNatElim P hz hs n')
  | pnatElimZero {P hz hs} : PRed (pNatElim P hz hs pZero) hz
  | pnatElimSucc {P hz hs n} : PRed (pNatElim P hz hs (pSucc n)) (pApp (pApp hs n) (pNatElim P hz hs n))
  | pemptyElimSubst {P e e'} : PRed e e' -> PRed (pEmptyElim P e) (pEmptyElim P e')
  | pfstSubst {p p'} : PRed p p' -> PRed (pFst p) (pFst p')
  | pfstPair {A B a b} : PRed (pFst (pPair A B a b)) a
  | psndSubst {p p'} : PRed p p' -> PRed (pSnd p) (pSnd p')
  | psndPair {A B a b} : PRed (pSnd (pPair A B a b)) b
  | pidElimRefl {A x P hr y A' z} : PRed (pIdElim A x P hr y (pRefl A' z)) hr
  | pidElimSubst {A x P hr y e e'} : PRed e e' -> PRed (pIdElim A x P hr y e) (pIdElim A x P hr y e')
  | pboolElimSubst {P ht hf b b'} : PRed b b' -> PRed (pBoolElim P ht hf b) (pBoolElim P ht hf b')
  | pboolElimTrue {P ht hf} : PRed (pBoolElim P ht hf pTrue) ht
  | pboolElimFalse {P ht hf} : PRed (pBoolElim P ht hf pFalse) hf
  | psumElimSubst {A B P hl hr s s'} : PRed s s' -> PRed (pSumElim A B P hl hr s) (pSumElim A B P hl hr s')
  | psumElimInl {A B P hl hr A' B' a} : PRed (pSumElim A B P hl hr (pInl A' B' a)) (psubst1 a hl)
  | psumElimInr {A B P hl hr A' B' b} : PRed (pSumElim A B P hl hr (pInr A' B' b)) (psubst1 b hr)
  | pelSubst {a a'} : PRed a a' -> PRed (pEl a) (pEl a')
  | pelU {e j} : PRed (pEl (pcU e j)) (pSort j)
  | pelNat {e} : PRed (pEl (pcNat e)) pNat
  | pelEmpty {e} : PRed (pEl (pcEmpty e)) pEmpty
  | pelProd {a b} : PRed (pEl (pcProd a b)) (pProd (pEl a) (pEl b))
  | pelSig {a b} : PRed (pEl (pcSig a b)) (pSig (pEl a) (pEl b))
  | pelId {a x y} : PRed (pEl (pcId a x y)) (pId (pEl a) x y)
  | pelUnit {e} : PRed (pEl (pcUnit e)) pUnit
  | pelBool {e} : PRed (pEl (pcBool e)) pBool
  | pelSum {a b} : PRed (pEl (pcSum a b)) (pSum (pEl a) (pEl b))
  | pliftSubst {e1 e2 a a'} : PRed a a' -> PRed (pLift e1 e2 a) (pLift e1 e2 a').

Inductive PRedStar : pterm -> pterm -> Type :=
  | pred_refl {t} : PRedStar t t
  | pred_step {t u w} : PRed t u -> PRedStar u w -> PRedStar t w.

(** * The instance of a step is D5's *)

Lemma iter_cLift_red k a a' : [a ⤳ a'] -> [Nat.iter k cLift a ⤳ Nat.iter k cLift a'].
Proof. intros r; induction k as [|k IH]; [exact r | exact (liftSubst IH)]. Qed.

Lemma pred_inst s κ t u : PRed t u -> [pinst s κ t ⤳ pinst s κ u].
Proof.
  intros r; induction r; cbn [pinst]; rewrite ?pinst_psubst1;
    try (apply iter_cLift_red; assumption); now constructor.
Qed.

Lemma pred_star_inst s κ t u : PRedStar t u -> [pinst s κ t ⤳* pinst s κ u].
Proof.
  intros r; induction r as [|t u w o _ IH]; [constructor | exact (redSuccAlg (pred_inst s κ _ _ o) IH)].
Qed.

(** * A reduct uses what its redex uses *)

Lemma pred_uses s t u : PRed t u -> forall p, In p (uses s u) -> In p (uses s t).
Proof.
  intros r; induction r; intros q Hq; try apply uses_psubst1 in Hq; cbn [uses] in *;
    rewrite ?in_app_iff in *; firstorder.
Qed.

Lemma pred_star_uses s t u : PRedStar t u -> forall p, In p (uses s u) -> In p (uses s t).
Proof. intros r; induction r as [|t u w o _ IH]; [easy | intros p Hp; exact (pred_uses s _ _ o p (IH p Hp))]. Qed.

Lemma uses_ok_pred_star Σ s t u : PRedStar t u -> uses_ok Σ s t -> uses_ok Σ s u.
Proof. intros r H c ls Hin; exact (H c ls (pred_star_uses s _ _ r _ Hin)). Qed.

Lemma covers_pred_star s V t u : PRedStar t u -> covers s V t -> covers s V u.
Proof. intros r H c ls Hin; exact (H c ls (pred_star_uses s _ _ r _ Hin)). Qed.

(** * Subject reduction *)

Section SubjectReduction.
Variables (Σ : psig) (C : list cstr) (Γ : list pterm).

(** At every instance, a typed term is convertible to each reduct of
    its instance by D5's reduction, a lift's steps included. *)
Theorem psubject_reduction_inst t A : PTyping Σ C Γ t A ->
  forall s, csat s C -> exists V0, uok Σ V0 /\ forall V, uok Σ V -> vincl V0 V ->
    forall u, [iat Σ V s Γ t ⤳* u] -> inhabited ([ ictx Σ V s Γ |-[ de ] iat Σ V s Γ t ≅ u : iat Σ V s Γ A ]).
Proof.
  intros D s Hs; destruct (D s Hs) as (_ & _ & _ & V0 & HV0 & _ & _ & _ & K).
  exists V0; split; [exact HV0 |]; intros V HV Hi u r; destruct (K V HV Hi) as [K'].
  destruct (subject_reduction K' r) as [[_ _ h]]; now constructor.
Qed.

Theorem psubject_reduction t u A : PTyping Σ C Γ t A -> PRedStar t u -> PConvTerm Σ C Γ t u A.
Proof.
  intros D r s Hs; destruct (D s Hs) as (HG & Ht & HA & V0 & HV0 & HcG & Hct & HcA & K).
  split; [exact HG |]; split; [exact Ht |]; split; [exact (uses_ok_pred_star _ _ _ _ r Ht) |].
  split; [exact HA |]; exists V0; split; [exact HV0 |]; split; [exact HcG |]; split; [exact Hct |].
  split; [exact (covers_pred_star _ _ _ _ r Hct) |]; split; [exact HcA |].
  intros V HV Hi; destruct (K V HV Hi) as [K'].
  destruct (subject_reduction K' (pred_star_inst _ _ _ _ r)) as [[_ _ h]]; now constructor.
Qed.

Corollary psubject_reduction_raw t u A : PTyping Σ C Γ t A -> PRedStar t u -> PTyping Σ C Γ u A.
Proof.
  intros D r s Hs; destruct (psubject_reduction t u A D r s Hs)
    as (HG & _ & Hu & HA & V0 & HV0 & HcG & _ & Hcu & HcA & K).
  split; [exact HG |]; split; [exact Hu |]; split; [exact HA |]; exists V0; split; [exact HV0 |].
  split; [exact HcG |]; split; [exact Hcu |]; split; [exact HcA |].
  intros V HV Hi; destruct (K V HV Hi) as [K']; exact (boundary_tm_conv_r K').
Qed.

Theorem psubject_reduction_type A B : PWfType Σ C Γ A -> PRedStar A B -> PConvType Σ C Γ A B.
Proof.
  intros D r s Hs; destruct (D s Hs) as (HG & HA & V0 & HV0 & HcG & HcA & K).
  split; [exact HG |]; split; [exact HA |]; split; [exact (uses_ok_pred_star _ _ _ _ r HA) |].
  exists V0; split; [exact HV0 |]; split; [exact HcG |]; split; [exact HcA |].
  split; [exact (covers_pred_star _ _ _ _ r HcA) |].
  intros V HV Hi; destruct (K V HV Hi) as [K'].
  destruct (subject_reduction_type K' (pred_star_inst _ _ _ _ r)) as [[_ _ h]]; now constructor.
Qed.

Corollary psubject_reduction_type_raw A B : PWfType Σ C Γ A -> PRedStar A B -> PWfType Σ C Γ B.
Proof.
  intros D r s Hs; destruct (psubject_reduction_type A B D r s Hs) as (HG & _ & HB & V0 & HV0 & HcG & _ & HcB & K).
  split; [exact HG |]; split; [exact HB |]; exists V0; split; [exact HV0 |].
  split; [exact HcG |]; split; [exact HcB |].
  intros V HV Hi; destruct (K V HV Hi) as [K']; exact (boundary_ty_conv_r K').
Qed.

End SubjectReduction.

(** * Example: a β-step at [T@{u}] *)

(** In the context [x : El T@{u}], [(λ x. x) x] is convertible to [x]. *)
Example beta_Tu : PConvTerm sigT nil (cons (pEl Tu) nil) (pApp (pLambda (pEl Tu) (pRel 0)) (pRel 0)) (pRel 0) (pEl Tu).
Proof.
  assert (HT : PTyping sigT nil nil Tu (pSort (LVar 0))).
  { exact (ptm_const sigT nil nil 0 _ (cons (LVar 0) nil) sigT_wf eq_refl
      (fun s _ c H => match H with end) (pwf_nil _ _ sigT_wf)). }
  pose proof (pwf_cons _ _ _ _ (pwf_nil _ _ sigT_wf) (pwf_el _ _ _ _ _ HT)) as H1.
  assert (HT1 : PTyping sigT nil (cons (pEl Tu) nil) Tu (pSort (LVar 0))).
  { exact (ptm_const sigT nil _ 0 _ (cons (LVar 0) nil) sigT_wf eq_refl (fun s _ c H => match H with end) H1). }
  pose proof (pwf_el _ _ _ _ _ HT1) as HE1.
  pose proof (ptm_lam _ _ _ _ _ _ HE1 (ptm_var _ _ _ 0 _ (pwf_cons _ _ _ _ H1 HE1) eq_refl)) as Hf.
  pose proof (ptm_app _ _ _ _ _ _ _ Hf (ptm_var _ _ _ 0 _ H1 eq_refl)) as Ha.
  exact (psubject_reduction _ _ _ _ _ _ Ha (pred_step pBRed pred_refl)).
Qed.
