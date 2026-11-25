(** The stuck forms of D5-Lvl's weak-head normalisation, at an
    instance (part (l5d3b2b2a) of docs/plans/d5-levels.md). A term
    whose head spine is in order ([pspine_ok]) and which has no step
    by LevelLiftNorm.v's [plstep] has an instance with no step of D5's
    reduction ([pinst_nostep]), so, when the term is typed, an instance
    in D5's weak-head normal form ([ptm_stuck_whnf]). The spine is in
    order when each constant on it has a variable as its instance (as
    an axiom's use has, LevelConstUnfold.v's [pinst_pax]), each lift on
    it of a code of a fixed level meets the conditions of its step
    (LevelLiftNorm.v's [leaf_ok]), and no eliminator's argument and no
    decoding's code on it is a lift: [plstep] steps a lift only at the
    head or under decodings and lifts, and has no step for D5's
    decoding of a lifted neutral code ([elLift]).
    Example: the instance of a lift of a variable has no step
    ([pinst_nostep_lift_var]).

    Source: Written here, after LevelLiftNorm.v's [plstep_spec].

    System: MLTTTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget.Levels Require Import LevelExpr LevelTerms LevelSig LevelCtx
  LevelCtxJudgments LevelNormalisation LevelLiftNorm LevelLiftLeaf.

(** D5's codes, at which a lift steps. *)
Definition tcode (t : term) : bool :=
  match t with
  | cU _ _ | cNat _ | cEmpty _ | cProd _ _ | cSig _ _ | cId _ _ _
  | cUnit _ | cBool _ | cSum _ _ => true
  | _ => false
  end.

(** Lifts of a term with no step that is not a code have no step. *)
Lemma lifts_nostep k a : (forall u, [a ⤳ u] -> False) -> tcode a = false ->
  forall u, [lifts k a ⤳ u] -> False.
Proof.
  intros Ha Hc; induction k as [|k IH]; cbn [lifts]; [exact Ha |].
  intros u r; inversion r; subst; try (exact (IH _ ltac:(eassumption))).
  all: destruct k; cbn [lifts] in *; subst; cbn in Hc; discriminate.
Qed.

Lemma lifts_tcode k a : tcode a = false -> tcode (lifts k a) = false.
Proof. destruct k; [exact (fun h => h) | reflexivity]. Qed.

Section Spine.
Variables (C : list cstr) (s : nat -> nat) (κ : nat -> list nat -> term).

Definition not_lift (t : pterm) : Prop := match t with pLift _ _ _ => False | _ => True end.

(** The head spine in order: constants with a variable as instance,
    lifts of codes of a fixed level stepping, and no lift as an
    eliminator's argument or a decoding's code. *)
Fixpoint pspine_ok (t : pterm) : Prop :=
  match t with
  | pConst c es => exists w, κ c (map (leval s) es) = tRel w
  | pApp f _ => not_lift f /\ pspine_ok f
  | pNatElim _ _ _ n => not_lift n /\ pspine_ok n
  | pEmptyElim _ e => not_lift e /\ pspine_ok e
  | pFst p => not_lift p /\ pspine_ok p
  | pSnd p => not_lift p /\ pspine_ok p
  | pIdElim _ _ _ _ _ e => not_lift e /\ pspine_ok e
  | pBoolElim _ _ _ b => not_lift b /\ pspine_ok b
  | pSumElim _ _ _ _ _ x => not_lift x /\ pspine_ok x
  | pEl a => not_lift a /\ pspine_ok a
  | pLift e1 e2 a => (forall e, leaf_level a = Some e -> leaf_ok C e e1 e2 = true) /\ pspine_ok a
  | _ => True
  end.

(** Off a lift, [plstep] is [pstep]. *)
Lemma plstep_pstep t : not_lift t -> pspine_ok t -> plstep C t = pstep t.
Proof.
  induction t; cbn [plstep]; intros Hn Hs; try reflexivity; [| destruct Hn].
  destruct Hs as [Hn' Hs]; cbn [pstep]; now rewrite (IHt Hn' Hs).
Qed.

Lemma option_map_none {A B} (f : A -> B) r : option_map f r = None -> r = None.
Proof. destruct r; cbn; congruence. Qed.

(** With no step, a lift's code is not a code former. *)
Lemma lift_step_none e1 e2 a : (forall e, leaf_level a = Some e -> leaf_ok C e e1 e2 = true) ->
  lift_step C e1 e2 a = None -> pcode a = false.
Proof.
  destruct a; cbn [lift_step pcode]; try discriminate; try reflexivity.
  all: unfold leaf_step; intros H; rewrite (H _ eq_refl); discriminate.
Qed.

(** The instance of a term in order with no step, not a code former,
    is not a code. *)
Lemma pinst_tcode t : pspine_ok t -> plstep C t = None -> pcode t = false ->
  tcode (pinst s κ t) = false.
Proof.
  induction t; cbn [pinst]; intros Hs Hst Hc; try reflexivity; try discriminate.
  - destruct Hs as [w ->]; reflexivity.
  - destruct Hs as [Hl Hs]; cbn [plstep] in Hst.
    destruct (lift_step C e1 e2 t) eqn:E; [discriminate |].
    apply lifts_tcode, IHt; [exact Hs | exact (option_map_none _ _ Hst) |].
    exact (lift_step_none _ _ _ Hl E).
Qed.

(** The instance of a term off a lift with its spine in order is of
    the head of the term, among D5's introductions. *)
Ltac inst_head :=
  match goal with
  | H : _ = pinst _ _ ?x |- _ => symmetry in H; inst_head
  | H : pinst _ _ ?x = _ |- _ =>
      destruct x; cbn [pinst] in H; try discriminate H;
      cbn [pspine_ok not_lift] in *;
      try match goal with
          | Hs : exists w, _ = tRel w |- _ =>
              let w := fresh "w" in let Hw := fresh "Hw" in
              destruct Hs as [w Hw]; rewrite Hw in H; discriminate H
          | Hn : False |- _ => destruct Hn
          end
  end.

(** A step function's result is none only when its argument's is. *)
Lemma app_step_none t a r : app_step t a r = None -> r = None.
Proof. destruct t; cbn; try discriminate; apply option_map_none. Qed.

Lemma natelim_step_none P hz hs n r : natelim_step P hz hs n r = None -> r = None.
Proof. destruct n; cbn; try discriminate; apply option_map_none. Qed.

Lemma fst_step_none p r : fst_step p r = None -> r = None.
Proof. destruct p; cbn; try discriminate; apply option_map_none. Qed.

Lemma snd_step_none p r : snd_step p r = None -> r = None.
Proof. destruct p; cbn; try discriminate; apply option_map_none. Qed.

Lemma idelim_step_none A x P hr y e r : idelim_step A x P hr y e r = None -> r = None.
Proof. destruct e; cbn; try discriminate; apply option_map_none. Qed.

Lemma boolelim_step_none P ht hf b r : boolelim_step P ht hf b r = None -> r = None.
Proof. destruct b; cbn; try discriminate; apply option_map_none. Qed.

Lemma sumelim_step_none A B P hl hr x r : sumelim_step A B P hl hr x r = None -> r = None.
Proof. destruct x; cbn; try discriminate; apply option_map_none. Qed.

Lemma el_step_none a r : el_step a r = None -> r = None.
Proof. destruct a; cbn; try discriminate; apply option_map_none. Qed.

Local Ltac step_none H :=
  first [ exact (app_step_none _ _ _ H) | exact (natelim_step_none _ _ _ _ _ H)
        | exact (option_map_none _ _ H) | exact (fst_step_none _ _ H)
        | exact (snd_step_none _ _ H) | exact (idelim_step_none _ _ _ _ _ _ _ H)
        | exact (boolelim_step_none _ _ _ _ _ H)
        | exact (sumelim_step_none _ _ _ _ _ _ _ H) | exact (el_step_none _ _ H) ].

(** A term in order with no step has an instance with no step. *)
Theorem pinst_nostep t : pspine_ok t -> plstep C t = None ->
  forall u, [pinst s κ t ⤳ u] -> False.
Proof.
  induction t; cbn [pinst]; intros Hs Hst u r.
  all: try (inversion r; fail).
  (* a constant *)
  1: destruct Hs as [w Hw]; rewrite Hw in r; inversion r.
  (* a lift *)
  10: { destruct Hs as [Hl Hs]; cbn [plstep] in Hst.
        destruct (lift_step C e1 e2 t) eqn:E; [discriminate |].
        apply option_map_none in Hst.
        exact (lifts_nostep _ _ (IHt Hs Hst) (pinst_tcode _ Hs Hst (lift_step_none _ _ _ Hl E)) _ r). }
  (* the eliminators and the decoding *)
  all: destruct Hs as [Hn Hs]; cbn [plstep] in Hst;
    try (cbn [pstep] in Hst; rewrite <- (plstep_pstep _ Hn Hs) in Hst).
  all: inversion r; subst.
  all: first
    [ inst_head; cbn in Hst; discriminate Hst
    | match goal with
      | IH : pspine_ok ?x -> _, H : [pinst _ _ ?x ⤳ _] |- _ =>
          exact (IH Hs ltac:(step_none Hst) _ H)
      end ].
Qed.

End Spine.

(** * Typed terms *)

Section Typed.
Variables (Σ : psig) (C : list cstr) (Γ : list pterm).

(** A reduction from a term with no step is no step. *)
Lemma nostep_red_whnf a v : (forall u, [a ⤳ u] -> False) -> [a ⤳* v] -> whnf v -> whnf a.
Proof. intros Ha r hv; destruct r as [|? ? ? o _]; [exact hv | destruct (Ha _ o)]. Qed.

(** A typed term and a well-formed type with no step, their spines in
    order at an instance, have that instance in weak-head normal form. *)
Theorem ptm_stuck_whnf t A : PTyping Σ C Γ t A -> plstep C t = None -> forall s, csat s C ->
  exists V0, uok Σ V0 /\ forall V, uok Σ V -> vincl V0 V ->
    pspine_ok C s (kn (length Γ) (kel Σ V)) t -> inhabited (whnf (iat Σ V s Γ t)).
Proof.
  intros D Hst s Hs; destruct (ptm_norm_inst Σ C Γ t A D s Hs) as (V0 & HV0 & K).
  exists V0; split; [exact HV0 |]; intros V HV Hi Hok.
  destruct (K V HV Hi) as [[v r hv]]; constructor.
  exact (nostep_red_whnf _ _ (pinst_nostep C s _ t Hok Hst) r hv).
Qed.

Theorem pty_stuck_whnf A : PWfType Σ C Γ A -> plstep C A = None -> forall s, csat s C ->
  exists V0, uok Σ V0 /\ forall V, uok Σ V -> vincl V0 V ->
    pspine_ok C s (kn (length Γ) (kel Σ V)) A -> inhabited (whnf (iat Σ V s Γ A)).
Proof.
  intros D Hst s Hs; destruct (pty_norm_inst Σ C Γ A D s Hs) as (V0 & HV0 & K).
  exists V0; split; [exact HV0 |]; intros V HV Hi Hok.
  destruct (K V HV Hi) as [[v r hv]]; constructor.
  exact (nostep_red_whnf _ _ (pinst_nostep C s _ A Hok Hst) r hv).
Qed.

End Typed.

(** * Example *)

(** A lift of a variable has no step, and its instance none either. *)
Example pinst_nostep_lift_var s κ u :
  [pinst s κ (pLift (LVar 0) (LVar 1) (pRel 0)) ⤳ u] -> False.
Proof.
  apply (pinst_nostep nil); [split; [intros e H; discriminate H | exact I] | reflexivity].
Qed.

