(** Weak-head normalisation for D5-Lvl (part (l3c4) of
    docs/plans/d5-levels.md). D5-Lvl's weak-head reduction [PRed]
    (LevelReduction.v) is decided by a step function ([pstep],
    [pstep_spec]). A typed term, at an assignment meeting its
    constraints, reduces by [PRed] to a term with no [PRed] step
    ([ptm_norm]), and a well-formed type likewise ([pty_norm]): each
    step's instance is a step of D5's deterministic reduction
    ([pred_inst], [ored_det]), whose sequence from the instance to a
    weak-head normal form, by D5's normalisation, bounds the steps. A
    term with no [PRed] step need not have a weak-head normal instance:
    a lift's own steps, which depend on its gap, and the unfolding of a
    defined constant happen only at the instance. So the instance, at
    every fitting list of uses, normalises in D5 ([ptm_norm_inst],
    [pty_norm_inst]). With no assignment meeting the constraints the
    judgments hold of every term, so [ptm_norm] takes one. Example: the
    reduct of [(λ x. x) x] by the step function ([pstep_beta]).

    Source: Written here, for the judgments of LevelCtxJudgments.v,
    from D5's normalisation (TypingProperties/Normalisation.v) at an
    instance, as LevelReduction.v takes D5's subject reduction.

    System: MLTTTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import DeclarativeInstances.
From Loquat.MLTTTarget.TypingProperties Require Import NormalisationDefinition Normalisation.
From Loquat.MLTTTarget.Levels Require Import LevelExpr LevelTerms LevelTermSubst LevelSig LevelCtx
  LevelCtxJudgments LevelReduction.

(** * A step function for [PRed] *)

Definition app_step (t a : pterm) (r : option pterm) : option pterm :=
  match t with pLambda _ b => Some (psubst1 a b) | _ => option_map (fun u => pApp u a) r end.

Definition natelim_step (P hz hs n : pterm) (r : option pterm) : option pterm :=
  match n with
  | pZero => Some hz
  | pSucc m => Some (pApp (pApp hs m) (pNatElim P hz hs m))
  | _ => option_map (pNatElim P hz hs) r
  end.

Definition fst_step (p : pterm) (r : option pterm) : option pterm :=
  match p with pPair _ _ a _ => Some a | _ => option_map pFst r end.

Definition snd_step (p : pterm) (r : option pterm) : option pterm :=
  match p with pPair _ _ _ b => Some b | _ => option_map pSnd r end.

Definition idelim_step (A x P hr y e : pterm) (r : option pterm) : option pterm :=
  match e with pRefl _ _ => Some hr | _ => option_map (pIdElim A x P hr y) r end.

Definition boolelim_step (P ht hf b : pterm) (r : option pterm) : option pterm :=
  match b with pTrue => Some ht | pFalse => Some hf | _ => option_map (pBoolElim P ht hf) r end.

Definition sumelim_step (A B P hl hr s : pterm) (r : option pterm) : option pterm :=
  match s with
  | pInl _ _ a => Some (psubst1 a hl)
  | pInr _ _ b => Some (psubst1 b hr)
  | _ => option_map (pSumElim A B P hl hr) r
  end.

Definition el_step (a : pterm) (r : option pterm) : option pterm :=
  match a with
  | pcU _ j => Some (pSort j)
  | pcNat _ => Some pNat
  | pcEmpty _ => Some pEmpty
  | pcProd a b => Some (pProd (pEl a) (pEl b))
  | pcSig a b => Some (pSig (pEl a) (pEl b))
  | pcId a x y => Some (pId (pEl a) x y)
  | pcUnit _ => Some pUnit
  | pcBool _ => Some pBool
  | pcSum a b => Some (pSum (pEl a) (pEl b))
  | _ => option_map pEl r
  end.

(** The reduct of a term by [PRed], if it has one. *)
Fixpoint pstep (t : pterm) : option pterm :=
  match t with
  | pApp t a => app_step t a (pstep t)
  | pNatElim P hz hs n => natelim_step P hz hs n (pstep n)
  | pEmptyElim P e => option_map (pEmptyElim P) (pstep e)
  | pFst p => fst_step p (pstep p)
  | pSnd p => snd_step p (pstep p)
  | pIdElim A x P hr y e => idelim_step A x P hr y e (pstep e)
  | pBoolElim P ht hf b => boolelim_step P ht hf b (pstep b)
  | pSumElim A B P hl hr s => sumelim_step A B P hl hr s (pstep s)
  | pEl a => el_step a (pstep a)
  | pLift e1 e2 a => option_map (pLift e1 e2) (pstep a)
  | _ => None
  end.

Lemma pstep_spec t : match pstep t with Some u => PRed t u | None => forall w, PRed t w -> False end.
Proof.
  induction t; cbn [pstep]; try (intros w r; inversion r; fail).
  all: match goal with |- context [pstep ?x] => destruct x end.
  all: cbn [app_step natelim_step fst_step snd_step idelim_step boolelim_step sumelim_step el_step].
  all: try (now constructor).
  all: match goal with |- context [pstep ?x] => destruct (pstep x) eqn:? end; cbn [option_map].
  all: try (now constructor).
  all: intros w r; inversion r; subst; eauto.
Qed.

Example pstep_beta : pstep (pApp (pLambda (pEl Tu) (pRel 0)) (pRel 0)) = Some (pRel 0).
Proof. reflexivity. Qed.

(** * Normalisation *)

(** A term whose instance reduces in D5 to a weak-head normal form
    reduces by [PRed] to a term with no step. *)
Lemma pnorm_red s κ a v : [a ⤳* v] -> whnf v ->
  forall t, pinst s κ t = a -> { u & PRedStar t u × (forall w, PRed u w -> False) }.
Proof.
  intros r hv; induction r as [a|a a' v o r IH]; intros t et; pose proof (pstep_spec t) as h;
    destruct (pstep t) as [u|] eqn:E.
  - exfalso; apply (whnf_nored _ (pinst s κ u) hv); rewrite <- et; exact (pred_inst s κ _ _ h).
  - exists t; split; [constructor | exact h].
  - pose proof (pred_inst s κ _ _ h) as o'; rewrite et in o'.
    destruct (IH hv u (eq_sym (ored_det o o'))) as (w & rw & hw).
    exists w; split; [exact (pred_step h rw) | exact hw].
  - exists t; split; [constructor | exact h].
Qed.

Section Normalisation.
Variables (Σ : psig) (C : list cstr) (Γ : list pterm).

Theorem ptm_norm t A : PTyping Σ C Γ t A -> forall s, csat s C ->
  inhabited { u & PRedStar t u × (forall w, PRed u w -> False) }.
Proof.
  intros D s Hs; destruct (D s Hs) as (_ & _ & _ & V0 & HV0 & _ & _ & _ & K).
  destruct (K V0 HV0 (fun _ _ h => h)) as [K'], (tm_norm K') as [[v r hv]].
  constructor; exact (pnorm_red _ _ _ _ r hv t eq_refl).
Qed.

Theorem pty_norm A : PWfType Σ C Γ A -> forall s, csat s C ->
  inhabited { B & PRedStar A B × (forall w, PRed B w -> False) }.
Proof.
  intros D s Hs; destruct (D s Hs) as (_ & _ & V0 & HV0 & _ & _ & K).
  destruct (K V0 HV0 (fun _ _ h => h)) as [K'], (ty_norm K') as [[v r hv]].
  constructor; exact (pnorm_red _ _ _ _ r hv A eq_refl).
Qed.

(** At every instance, a typed term and a well-formed type normalise
    by D5's reduction, a lift's steps and the constants' bodies
    included. *)
Theorem ptm_norm_inst t A : PTyping Σ C Γ t A -> forall s, csat s C ->
  exists V0, uok Σ V0 /\ forall V, uok Σ V -> vincl V0 V -> inhabited (normalising (iat Σ V s Γ t)).
Proof.
  intros D s Hs; destruct (D s Hs) as (_ & _ & _ & V0 & HV0 & _ & _ & _ & K).
  exists V0; split; [exact HV0 |]; intros V HV Hi; destruct (K V HV Hi) as [K']; exact (tm_norm K').
Qed.

Theorem pty_norm_inst A : PWfType Σ C Γ A -> forall s, csat s C ->
  exists V0, uok Σ V0 /\ forall V, uok Σ V -> vincl V0 V -> inhabited (normalising (iat Σ V s Γ A)).
Proof.
  intros D s Hs; destruct (D s Hs) as (_ & _ & V0 & HV0 & _ & _ & K).
  exists V0; split; [exact HV0 |]; intros V HV Hi; destruct (K V HV Hi) as [K']; exact (ty_norm K').
Qed.

End Normalisation.
