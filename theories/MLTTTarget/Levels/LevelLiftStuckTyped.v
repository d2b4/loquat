(** The stuck forms of D5-Lvl's weak-head normalisation, from typing
    (part (l5d3b2b2b) of docs/plans/d5-levels.md). A typed term whose
    head spine has axioms as its constants, each lift of a code of a
    fixed level typed as the lift rule types it, no decoding of a lift,
    and as an eliminator's argument no lift whose gap the constraints
    make zero ([pspine_hyp]) has its spine in order at every instance
    its typing gives (LevelLiftStuck.v's [pspine_ok]; [ptm_spine_ok]),
    so with no step by [plstep] an instance in D5's weak-head normal
    form ([ptm_stuck_typed_whnf]). An axiom's use has a variable as its
    instance (LevelConstUnfold.v's [pinst_pax]); a lift so typed meets
    its step's conditions (LevelLiftLeaf.v's [leaf_ok_typed]); and a
    lift as an eliminator's argument has a gap of zero at every
    assignment meeting the constraints ([inst_gaps_zero]), since at a
    positive gap its instance is a lift of D5, typed at a universe and
    not at the type the eliminator takes ([clift_not_former]), so the
    constraints make its gap zero ([centails_iff]).
    Example: an application of a lift of a variable whose gap the
    constraints make zero is out of [pspine_hyp]
    ([pspine_hyp_app_lift]).

    Source: Written here, over D5's generation ([termGen']) and the
    injectivity of its type constructors ([ty_conv_inj]).

    System: MLTTTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import DeclarativeInstances.
From Loquat.MLTTTarget.TypingProperties Require Import ConvCtx TypeConstructors.
From Loquat.MLTTTarget.Levels Require Import LevelExpr LevelEntail LevelEntailSplit LevelTerms
  LevelSig LevelCtx LevelCtxJudgments LevelConstUnfold LevelLiftNorm
  LevelLiftLeaf LevelLiftStuck.

Import DeclarativeTypingData.

(** * Lifts at an eliminator's argument, at an instance *)

(** D5's lift is typed at a universe, so not at the type of an
    eliminator's argument. *)
Definition tformer (T : term) : bool :=
  match T with
  | tProd _ _ | tNat | tEmpty | tSig _ _ | tId _ _ _ | tBool | tSum _ _ => true
  | _ => false
  end.

Lemma clift_not_former {Δ Y T} : [Δ |- cLift Y : T] -> whnf T -> tformer T = true -> False.
Proof.
  intros J wT hT; destruct (termGen' _ _ _ J) as [(T' & gd & eT)]; cbn in gd.
  destruct gd as (l & -> & _).
  pose proof (ty_conv_inj whnf_tSort wT eT) as v.
  destruct T; cbn in hT, v; try discriminate hT; exact v.
Qed.

(** A typed lift's code is typed. *)
Lemma lifts_typed {Δ k a T} : [Δ |- lifts k a : T] -> inhabited (∑ T', [Δ |- a : T']).
Proof.
  revert T; induction k as [|k IH]; cbn [lifts]; intros T J; [exact (inhabits (T; J)) |].
  destruct (termGen' _ _ _ J) as [(T' & gd & _)]; cbn in gd.
  destruct gd as (l & _ & J'); exact (IH _ J').
Qed.

Section Gaps.
Variables (s : nat -> nat) (κ : nat -> list nat -> term).

Definition elim_gap (x : pterm) : Prop :=
  match x with pLift e1 e2 _ => leval s e2 - leval s e1 = 0 | _ => True end.

(** Each lift as an eliminator's argument on the head spine has a gap
    of zero. *)
Fixpoint gaps_zero (t : pterm) : Prop :=
  match t with
  | pApp f _ => elim_gap f /\ gaps_zero f
  | pNatElim _ _ _ n => elim_gap n /\ gaps_zero n
  | pEmptyElim _ e => elim_gap e /\ gaps_zero e
  | pFst p => elim_gap p /\ gaps_zero p
  | pSnd p => elim_gap p /\ gaps_zero p
  | pIdElim _ _ _ _ _ e => elim_gap e /\ gaps_zero e
  | pBoolElim _ _ _ b => elim_gap b /\ gaps_zero b
  | pSumElim _ _ _ _ _ x => elim_gap x /\ gaps_zero x
  | pLift _ _ a => gaps_zero a
  | pEl a => gaps_zero a
  | _ => True
  end.

Lemma elim_gap_typed {Δ x T} : [Δ |- pinst s κ x : T] -> whnf T -> tformer T = true ->
  elim_gap x.
Proof.
  intros J wT hT; destruct x; cbn [elim_gap]; try exact I.
  cbn [pinst] in J; destruct (leval s e2 - leval s e1) as [|k]; [reflexivity |].
  exfalso; exact (clift_not_former J wT hT).
Qed.

(** A term typed at an instance has its eliminators' lifts at a gap of
    zero. *)
Theorem inst_gaps_zero t : forall Δ T, [Δ |- pinst s κ t : T] -> gaps_zero t.
Proof.
  induction t; intros Δ T J; cbn [gaps_zero]; try exact I.
  all: try (cbn [pinst] in J; destruct (lifts_typed J) as [[T' J']]; exact (IHt _ _ J')).
  all: cbn [pinst] in J; destruct (termGen' _ _ _ J) as [(T' & gd & _)]; cbn in gd;
    try (destruct gd; fail).
  all: repeat match goal with
    | H : ∑ _, _ |- _ => destruct H
    | H : _ × _ |- _ => destruct H
    | H : [× _, _ & _] |- _ => destruct H
    | H : [× _, _, _ & _] |- _ => destruct H
    | H : [× _, _, _, _ & _] |- _ => destruct H
    | H : [× _, _, _, _, _, _ & _] |- _ => destruct H
    end.
  all: match goal with
    | IH : forall Δ T, [Δ |- pinst s κ ?x : T] -> gaps_zero ?x, H : [_ |- pinst s κ ?x : _] |- _ =>
        split; [exact (elim_gap_typed H ltac:(constructor) eq_refl) | exact (IH _ _ H)]
    end.
Qed.

End Gaps.

(** * The spine in order, from typing *)

Section Spine.
Variables (Σ : psig) (C : list cstr) (Γ : list pterm).

Definition elim_hyp (x : pterm) : Prop :=
  match x with pLift e1 e2 _ => centails C (CLe e2 e1) = false | _ => True end.

(** The hypotheses on the head spine: axioms as constants, lifts of
    codes of a fixed level typed by the lift rule, no decoding of a
    lift, and as an eliminator's argument no lift whose gap the
    constraints make zero. *)
Fixpoint pspine_hyp (t : pterm) : Prop :=
  match t with
  | pConst c _ => exists C' A', nth_error Σ c = Some (PAx C' A')
  | pApp f _ => elim_hyp f /\ pspine_hyp f
  | pNatElim _ _ _ n => elim_hyp n /\ pspine_hyp n
  | pEmptyElim _ e => elim_hyp e /\ pspine_hyp e
  | pFst p => elim_hyp p /\ pspine_hyp p
  | pSnd p => elim_hyp p /\ pspine_hyp p
  | pIdElim _ _ _ _ _ e => elim_hyp e /\ pspine_hyp e
  | pBoolElim _ _ _ b => elim_hyp b /\ pspine_hyp b
  | pSumElim _ _ _ _ _ x => elim_hyp x /\ pspine_hyp x
  | pEl a => not_lift a /\ pspine_hyp a
  | pLift e1 e2 a => (forall e, leaf_level a = Some e ->
      inhabited (PTyping Σ C Γ a (pSort e1)) /\ forall s, csat s C -> leval s e1 <= leval s e2)
      /\ pspine_hyp a
  | _ => True
  end.

(** A lift as an eliminator's argument whose gap is zero at every
    assignment meeting the constraints has a gap the constraints make
    zero. *)
Lemma elim_not_lift x : elim_hyp x -> (forall s, csat s C -> elim_gap s x) -> not_lift x.
Proof.
  destruct x; cbn [elim_hyp elim_gap not_lift]; try (intros; exact I).
  intros Hf Hz.
  assert (Ht : centails C (CLe e2 e1) = true).
  { apply centails_iff; intros s Hs; cbn [csat1]; pose proof (Hz s Hs); lia. }
  congruence.
Qed.

Lemma spine_ok_at s V n t : pspine_hyp t -> (forall s', csat s' C -> gaps_zero s' t) ->
  covers s V t -> pspine_ok C s (kn n (kel Σ V)) t.
Proof.
  induction t; cbn [pspine_hyp gaps_zero pspine_ok]; intros Hh Hz Hc; try exact I.
  1: { destruct Hh as (C' & A' & Hn).
    destruct (pinst_pax Σ V s c es C' A' Hn (Hc c _ (or_introl eq_refl))) as [w Hw].
    cbn [pinst] in Hw; exists (n + w); rewrite kn_ren, Hw; reflexivity. }
  all: destruct Hh as [Hf Hh].
  all: match goal with
    | Hf : forall e, leaf_level ?a = Some e -> _ |- _ =>
        split;
        [ intros e He; destruct (Hf e He) as [[Ha] Hle]; exact (leaf_ok_typed Σ C Γ a e _ _ He Ha Hle)
        | apply IHt; [exact Hh | exact Hz | intros c ls h; apply Hc; exact h] ]
    | IH : pspine_hyp ?x -> _ -> _ -> pspine_ok _ _ _ ?x |- _ =>
        split;
        [ first [ exact Hf | exact (elim_not_lift x Hf (fun s' h => proj1 (Hz s' h))) ]
        | apply IH; [ exact Hh
                    | first [ exact (fun s' h => proj2 (Hz s' h)) | exact Hz ]
                    | intros c ls h; apply Hc; cbn [uses]; rewrite ?in_app_iff; tauto ] ]
    end.
Qed.

(** A typed term whose spine meets the hypotheses has its spine in
    order at every instance its typing gives. *)
Theorem ptm_spine_ok t A : PTyping Σ C Γ t A -> pspine_hyp t -> forall s, csat s C ->
  exists V0, uok Σ V0 /\ forall V, uok Σ V -> vincl V0 V ->
    pspine_ok C s (kn (length Γ) (kel Σ V)) t.
Proof.
  intros D Hh s Hs.
  assert (Hz : forall s', csat s' C -> gaps_zero s' t).
  { intros s' Hs'; destruct (D s' Hs') as (_ & _ & _ & V0 & HV0 & _ & _ & _ & K).
    destruct (K V0 HV0 (fun _ _ h => h)) as [J]; exact (inst_gaps_zero s' _ t _ _ J). }
  destruct (D s Hs) as (_ & _ & _ & V0 & HV0 & _ & Hc & _ & _).
  exists V0; split; [exact HV0 |]; intros V HV Hi.
  apply spine_ok_at; [exact Hh | exact Hz | intros c ls h; exact (Hi c ls (Hc c ls h))].
Qed.

(** So such a term with no step has its instance in weak-head normal
    form. *)
Theorem ptm_stuck_typed_whnf t A : PTyping Σ C Γ t A -> plstep C t = None -> pspine_hyp t ->
  forall s, csat s C ->
  exists V0, uok Σ V0 /\ forall V, uok Σ V -> vincl V0 V -> inhabited (whnf (iat Σ V s Γ t)).
Proof.
  intros D Hst Hh s Hs.
  destruct (ptm_stuck_whnf Σ C Γ t A D Hst s Hs) as (V1 & HV1 & K1).
  destruct (ptm_spine_ok t A D Hh s Hs) as (V2 & HV2 & K2).
  exists (vunion V1 V2); split; [exact (uok_union _ _ _ HV1 HV2) |]; intros V HV Hi.
  exact (K1 V HV (vincl_union_l _ _ _ Hi) (K2 V HV (vincl_union_r _ _ _ Hi))).
Qed.

End Spine.

(** * Example *)

(** An application of a lift of a variable at equal levels is out of
    the hypotheses: the decider removes such a lift first. *)
Example pspine_hyp_app_lift :
  pspine_hyp nil nil nil (pApp (pLift (LVar 0) (LVar 0) (pRel 0)) (pRel 1)) -> False.
Proof. intros [H _]; vm_compute in H; discriminate H. Qed.

