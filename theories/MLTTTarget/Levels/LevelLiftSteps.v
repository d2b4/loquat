(** The steps of D5-Lvl that push a lift across a gap into a code
    former (part (l5c) of docs/plans/d5-levels.md). D5 lifts a code by
    one level at a time, and pushes each lift into the code's former
    ([liftU] to [liftSum] of D5's untyped reduction); a lift of D5-Lvl
    across the gap from [e1] to [e2] is at an instance that many lifts.
    Into a former of codes ([pcProd], [pcSig], [pcId], [pcSum]) the
    lift is pushed at every gap, so its step needs no condition; a code
    of a fixed level [e] ([pcU], [pcNat], [pcEmpty], [pcUnit],
    [pcBool]) is lifted to the code at [e2] when [e] is [e1] and [e1]
    is at most [e2], conditions the constraints entail as [centails]
    decides ([PLiftStep]). With the steps of [PRed], and under decoding
    and lifts ([PLRed]), the instance of each step at every assignment
    meeting the constraints is a reduction of D5 ([plred_star_inst]),
    so a typed term is convertible to each of its reducts, and a type
    to each of its reducts ([plsubject_reduction],
    [plsubject_reduction_type]). Example: a lift of [ℕ] at [u] to
    [u + 1] steps to [ℕ] at [u + 1] ([lift_nat_conv]).

    Source: Written here, following the note of the experiment
    docs/experiments/level-variables.md ("What stays open"), which
    names these steps and their condition, and D5's reduction of
    lifts, Syntax/UntypedReduction.v. The subject reduction is
    LevelReduction.v's, at these steps.

    System: MLTTTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import DeclarativeTyping DeclarativeInstances.
From Loquat.MLTTTarget.TypingProperties Require Import SubjectReductionSteps.
From Loquat.MLTTTarget.Levels Require Import LevelExpr LevelEntail LevelTerms LevelSig
  LevelSigJudgments LevelCtxJudgments LevelCtxCodes LevelReduction.
Import DeclarativeTypingData.

(** * Lifts of codes in D5 *)

Lemma lifts_star n a a' : [a ⤳* a'] -> [lifts n a ⤳* lifts n a'].
Proof. intros r; induction n as [|n IH]; [exact r | exact (redalg_lift IH)]. Qed.

(** A code of a fixed level, lifted [n] times, reduces to the code [n]
    levels up. *)
Lemma lifts_leaf (f : nat -> term) (H : forall l, [cLift (f l) ⤳ f (S l)]) n l m :
  n + l = m -> [lifts n (f l) ⤳* f m].
Proof.
  intros <-; induction n as [|n IH]; cbn; [reflexivity |].
  etransitivity; [exact (redalg_lift IH) | exact (redalg_one_step (H _))].
Qed.

(** A former of codes, lifted [n] times, reduces to the former of the
    lifted codes. *)
Lemma lifts_bin (g : term -> term -> term)
  (H : forall a b, [cLift (g a b) ⤳ g (cLift a) (cLift b)]) n a b :
  [lifts n (g a b) ⤳* g (lifts n a) (lifts n b)].
Proof.
  induction n as [|n IH]; cbn; [reflexivity |].
  etransitivity; [exact (redalg_lift IH) | exact (redalg_one_step (H _ _))].
Qed.

Lemma lifts_un (g : term -> term) (H : forall a, [cLift (g a) ⤳ g (cLift a)]) n a :
  [lifts n (g a) ⤳* g (lifts n a)].
Proof.
  induction n as [|n IH]; cbn; [reflexivity |].
  etransitivity; [exact (redalg_lift IH) | exact (redalg_one_step (H _))].
Qed.

(** * The steps *)

Section Steps.
Variable C : list cstr.

(** A lift's step into a code former, under constraints [C]. *)
Inductive PLiftStep : pterm -> pterm -> Type :=
  | plU {e1 e2 e j} : centails C (CEq e e1) = true -> centails C (CLe e1 e2) = true ->
      PLiftStep (pLift e1 e2 (pcU e j)) (pcU e2 j)
  | plNat {e1 e2 e} : centails C (CEq e e1) = true -> centails C (CLe e1 e2) = true ->
      PLiftStep (pLift e1 e2 (pcNat e)) (pcNat e2)
  | plEmpty {e1 e2 e} : centails C (CEq e e1) = true -> centails C (CLe e1 e2) = true ->
      PLiftStep (pLift e1 e2 (pcEmpty e)) (pcEmpty e2)
  | plUnit {e1 e2 e} : centails C (CEq e e1) = true -> centails C (CLe e1 e2) = true ->
      PLiftStep (pLift e1 e2 (pcUnit e)) (pcUnit e2)
  | plBool {e1 e2 e} : centails C (CEq e e1) = true -> centails C (CLe e1 e2) = true ->
      PLiftStep (pLift e1 e2 (pcBool e)) (pcBool e2)
  | plProd {e1 e2 a b} :
      PLiftStep (pLift e1 e2 (pcProd a b)) (pcProd (pLift e1 e2 a) (pLift e1 e2 b))
  | plSig {e1 e2 a b} :
      PLiftStep (pLift e1 e2 (pcSig a b)) (pcSig (pLift e1 e2 a) (pLift e1 e2 b))
  | plId {e1 e2 a x y} : PLiftStep (pLift e1 e2 (pcId a x y)) (pcId (pLift e1 e2 a) x y)
  | plSum {e1 e2 a b} :
      PLiftStep (pLift e1 e2 (pcSum a b)) (pcSum (pLift e1 e2 a) (pLift e1 e2 b)).

(** The steps of [PRed] and the lifts' steps, under decoding and
    lifts. *)
Inductive PLRed : pterm -> pterm -> Type :=
  | plred_pred {t u} : PRed t u -> PLRed t u
  | plred_lift {t u} : PLiftStep t u -> PLRed t u
  | plred_el {a a'} : PLRed a a' -> PLRed (pEl a) (pEl a')
  | plred_liftSubst {e1 e2 a a'} : PLRed a a' -> PLRed (pLift e1 e2 a) (pLift e1 e2 a').

Inductive PLRedStar : pterm -> pterm -> Type :=
  | plred_refl {t} : PLRedStar t t
  | plred_step {t u w} : PLRed t u -> PLRedStar u w -> PLRedStar t w.

(** * The instance of a step is a reduction of D5 *)

(** At a code of a fixed level, the instance's gap and level sum to the
    instance of [e2]. *)
Local Lemma leaf_gap s e e1 e2 : centails C (CEq e e1) = true -> centails C (CLe e1 e2) = true ->
  csat s C -> leval s e2 - leval s e1 + leval s e = leval s e2.
Proof.
  intros H1 H2 Hs; pose proof (centails_sound _ _ H1 s Hs) as E1;
    pose proof (centails_sound _ _ H2 s Hs) as E2; cbn in E1, E2; lia.
Qed.

Lemma plift_step_inst s κ t u : PLiftStep t u -> csat s C -> [pinst s κ t ⤳* pinst s κ u].
Proof.
  intros r Hs; destruct r as [e1 e2 e j H1 H2|e1 e2 e H1 H2|e1 e2 e H1 H2|e1 e2 e H1 H2
    |e1 e2 e H1 H2| | | |]; cbn [pinst];
    try pose proof (leaf_gap s e e1 e2 H1 H2 Hs) as E.
  - exact (lifts_leaf (fun l => cU l (leval s j)) (fun l => liftU) _ _ _ E).
  - exact (lifts_leaf cNat (fun l => liftNat) _ _ _ E).
  - exact (lifts_leaf cEmpty (fun l => liftEmpty) _ _ _ E).
  - exact (lifts_leaf cUnit (fun l => liftUnit) _ _ _ E).
  - exact (lifts_leaf cBool (fun l => liftBool) _ _ _ E).
  - exact (lifts_bin cProd (fun a b => liftProd) _ _ _).
  - exact (lifts_bin cSig (fun a b => liftSig) _ _ _).
  - exact (lifts_un (fun a => cId a _ _) (fun a => liftId) _ _).
  - exact (lifts_bin cSum (fun a b => liftSum) _ _ _).
Qed.

Lemma plred_inst s κ t u : PLRed t u -> csat s C -> [pinst s κ t ⤳* pinst s κ u].
Proof.
  intros r Hs; induction r as [t u r|t u r|a a' r IH|e1 e2 a a' r IH]; cbn [pinst].
  - exact (redalg_one_step (pred_inst s κ _ _ r)).
  - exact (plift_step_inst s κ _ _ r Hs).
  - exact (redalg_el IH).
  - exact (lifts_star _ _ _ IH).
Qed.

Lemma plred_star_inst s κ t u : PLRedStar t u -> csat s C -> [pinst s κ t ⤳* pinst s κ u].
Proof.
  intros r Hs; induction r as [|t u w o _ IH]; [reflexivity |].
  etransitivity; [exact (plred_inst s κ _ _ o Hs) | exact IH].
Qed.

(** * A reduct uses what its redex uses *)

Lemma plred_uses s t u : PLRed t u -> forall p, In p (uses s u) -> In p (uses s t).
Proof.
  intros r; induction r as [t u r|t u r| |]; intros q Hq.
  - exact (pred_uses s _ _ r q Hq).
  - destruct r; cbn [uses] in *; rewrite ?in_app_iff in *; firstorder.
  - exact (IHr q Hq).
  - exact (IHr q Hq).
Qed.

Lemma plred_star_uses s t u : PLRedStar t u -> forall p, In p (uses s u) -> In p (uses s t).
Proof.
  intros r; induction r as [|t u w o _ IH]; [easy |].
  intros p Hp; exact (plred_uses s _ _ o p (IH p Hp)).
Qed.

End Steps.

(** * Subject reduction *)

Section SubjectReduction.
Variables (Σ : psig) (C : list cstr) (Γ : list pterm).

Theorem plsubject_reduction t u A : PTyping Σ C Γ t A -> PLRedStar C t u ->
  PConvTerm Σ C Γ t u A.
Proof.
  intros D r s Hs; destruct (D s Hs) as (HG & Ht & HA & V0 & HV0 & HcG & Hct & HcA & K).
  assert (Hu : uses_ok Σ s u) by (intros c ls Hin; exact (Ht c ls (plred_star_uses _ _ _ _ r _ Hin))).
  assert (Hcu : covers s V0 u) by (intros c ls Hin; exact (Hct c ls (plred_star_uses _ _ _ _ r _ Hin))).
  split; [exact HG |]; split; [exact Ht |]; split; [exact Hu |].
  split; [exact HA |]; exists V0; split; [exact HV0 |]; split; [exact HcG |]; split; [exact Hct |].
  split; [exact Hcu |]; split; [exact HcA |].
  intros V HV Hi; destruct (K V HV Hi) as [K'].
  destruct (subject_reduction K' (plred_star_inst _ _ _ _ _ r Hs)) as [[_ _ h]]; now constructor.
Qed.

Theorem plsubject_reduction_type A B : PWfType Σ C Γ A -> PLRedStar C A B ->
  PConvType Σ C Γ A B.
Proof.
  intros D r s Hs; destruct (D s Hs) as (HG & HA & V0 & HV0 & HcG & HcA & K).
  assert (HB : uses_ok Σ s B) by (intros c ls Hin; exact (HA c ls (plred_star_uses _ _ _ _ r _ Hin))).
  assert (HcB : covers s V0 B) by (intros c ls Hin; exact (HcA c ls (plred_star_uses _ _ _ _ r _ Hin))).
  split; [exact HG |]; split; [exact HA |]; split; [exact HB |].
  exists V0; split; [exact HV0 |]; split; [exact HcG |]; split; [exact HcA |].
  split; [exact HcB |].
  intros V HV Hi; destruct (K V HV Hi) as [K'].
  destruct (subject_reduction_type K' (plred_star_inst _ _ _ _ _ r Hs)) as [[_ _ h]]; now constructor.
Qed.

End SubjectReduction.

(** * Example: a lift of [ℕ] at [u] to [u + 1] *)

(** With no constraints, [ℕ] at [u], lifted to [u + 1], is convertible
    to [ℕ] at [u + 1]. *)
Example lift_nat_conv : PConvTerm nil nil nil
  (pLift (LVar 0) (LSucc (LVar 0)) (pcNat (LVar 0))) (pcNat (LSucc (LVar 0)))
  (pSort (LSucc (LVar 0))).
Proof.
  apply plsubject_reduction.
  - apply ptm_lift; [intros s _; cbn; lia |].
    exact (ptm_cNat _ _ _ _ (pwf_nil _ _ pwfNil)).
  - eapply plred_step; [apply plred_lift, plNat; vm_compute; reflexivity | apply plred_refl].
Qed.
