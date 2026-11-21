(** A lift's step at a code of a fixed level, on typed terms (part
    (l5d3b2a) of docs/plans/d5-levels.md). For a lift whose code is
    typed at the lift's source level, below its target at every
    assignment meeting the constraints, as the lift rule types it
    (LevelCtxCodes.v's [ptm_lift]), the conditions of the step hold
    ([leaf_ok_typed]), so [lift_step] steps at every code former
    ([lift_step_typed]): the code's level is the source's at every
    instance, by D5's generation and the injectivity of universes, and
    [centails] is complete (LevelEntailSplit.v's [centails_iff]).
    A lift typed otherwise may have no step and an instance not in
    weak-head normal form: [pLift v0 v1 (pcNat v0)] at [pSort (max v0 v1)]
    ([plift_stuck_typed], [plift_stuck_not_whnf]).

    Source: Written here.

    System: MLTTTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import Lia.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import DeclarativeTyping DeclarativeInstances
  DeclarativeInduction.
From Loquat.MLTTTarget.TypingProperties Require Import TypeConstructors.
From Loquat.MLTTTarget.TypingProperties Require WeakDeclarativeInstance.
From Loquat.MLTTTarget.LogicalRelation Require Reduction.
From Loquat.MLTTTarget.Levels Require Import LevelExpr LevelEntailSplit LevelTerms LevelSig
  LevelSigJudgments LevelCtx LevelCtxJudgments LevelCtxCodes LevelLiftNorm.

Import DeclarativeTypingData.

(** The level of a code of a fixed level. *)
Definition leaf_level (a : pterm) : option lvl :=
  match a with
  | pcU e _ | pcNat e | pcEmpty e | pcUnit e | pcBool e => Some e
  | _ => None
  end.

(** The code formers, at which a lift steps. *)
Definition pcode (a : pterm) : bool :=
  match a with
  | pcU _ _ | pcNat _ | pcEmpty _ | pcUnit _ | pcBool _
  | pcProd _ _ | pcSig _ _ | pcId _ _ _ | pcSum _ _ => true
  | _ => false
  end.

(** At an instance, a code of a fixed level typed at a universe has
    that universe's level. *)
Lemma leaf_level_inst {Δ s κ a e l} : leaf_level a = Some e ->
  [Δ |- pinst s κ a : U l] -> leval s e = l.
Proof.
  intros He J; destruct (_termGen _ _ _ J) as (A' & gd & eA).
  destruct a; cbn in He; try discriminate; injection He as <-; cbn in gd.
  all: repeat match goal with H : _ × _ |- _ => destruct H end; subst A'.
  all: destruct eA as [eA | eA]; [injection eA; lia | exact (univ_ty_inj eA)].
Qed.

Section Leaf.
Variables (Σ : psig) (C : list cstr) (Γ : list pterm).

(** The conditions of a lift's step at a code of a fixed level hold
    when the code is typed at the source level, below the target. *)
Theorem leaf_ok_typed a e e1 e2 : leaf_level a = Some e ->
  PTyping Σ C Γ a (pSort e1) -> (forall s, csat s C -> leval s e1 <= leval s e2) ->
  leaf_ok C e e1 e2 = true.
Proof.
  intros He Ha Hle; unfold leaf_ok; apply andb_true_intro; split; apply centails_iff;
    intros s Hs; cbn [csat1]; [| exact (Hle s Hs)].
  destruct (Ha s Hs) as (_ & _ & _ & V0 & HV0 & _ & _ & _ & K).
  destruct (K V0 HV0 (fun _ _ h => h)) as [J]; unfold iat in J; cbn [pinst] in J.
  exact (leaf_level_inst He J).
Qed.

(** So a lift so typed of a code former steps. *)
Corollary lift_step_typed a e1 e2 : pcode a = true ->
  PTyping Σ C Γ a (pSort e1) -> (forall s, csat s C -> leval s e1 <= leval s e2) ->
  exists u, lift_step C e1 e2 a = Some u.
Proof.
  intros Hc Ha Hle; destruct a; cbn in Hc; try discriminate; cbn [lift_step]; try (eexists; reflexivity).
  all: unfold leaf_step; erewrite (leaf_ok_typed _ _ e1 e2 _ Ha Hle); eexists; reflexivity.
  Unshelve. all: reflexivity.
Qed.

End Leaf.

(** * A lift typed otherwise *)

Local Notation ty_lifts := (Reduction.ty_lifts
  (H := WeakDeclarativeInstance.WeakDeclarativeTypingProperties.DeclarativeTypingProperties)).

(** A lift of [ℕ] at [v0] to [v1] is typed at [max(v0, v1)], with no
    condition on the levels; it has no step (LevelLiftNorm.v's
    [plstep_lift_nat_stuck]), and at [v0 = 0], [v1 = 1] its instance
    steps. *)
Example plift_stuck_typed :
  PTyping nil nil nil (pLift (LVar 0) (LVar 1) (pcNat (LVar 0))) (pSort (LMax (LVar 0) (LVar 1))).
Proof.
  apply ptm_of_ctx; [exact (pwf_nil nil nil pwfNil) | split; reflexivity |].
  intros s _ Δ κ HΔ; cbn [pinst leval].
  pose proof (ty_lifts (s 1 - s 0) (wfTermcNat (l := s 0) HΔ)) as J.
  replace (Nat.max (s 0) (s 1)) with (s 1 - s 0 + s 0) by lia; exact J.
Qed.

Example plift_stuck_not_whnf κ :
  whnf (pinst (fun n => n) κ (pLift (LVar 0) (LVar 1) (pcNat (LVar 0)))) -> False.
Proof. intros h; cbn in h; exact (whnf_nored _ _ h liftNat). Qed.
