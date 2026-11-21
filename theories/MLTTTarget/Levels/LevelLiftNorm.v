(** The weak-head normalisation of D5-Lvl with a lift's steps, for
    its decider (part (l5d3b1) of docs/plans/d5-levels.md): [plstep C]
    gives a term's reduct by LevelLiftSteps.v's [PLRed], D5's steps
    and those pushing a lift into a code former, whose conditions
    [centails] decides, or none ([plstep_spec]); [plwhnf] iterates it
    on fuel. At an assignment meeting the constraints, a typed term and
    a well-formed type reach a term with no step ([ptm_plwhnf],
    [pty_plwhnf]): each step's instance is D5's reduction, a step of
    [PRed] one step of D5 and a lift's step perhaps none, but with fewer
    lifts at the head ([plred_cases]), and D5's reduction is
    deterministic.
    Example: a lift of [ℕ] at [u] steps to [ℕ] at [max(u, v)]
    ([plstep_lift_nat]), and has no step to [v]
    ([plstep_lift_nat_stuck]).

    Source: Written here, after LevelNormalisation.v's [pstep] and
    [pnorm_red], with the lift's steps of LevelLiftSteps.v.

    System: MLTTTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import Lia.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget.TypingProperties Require Import Normalisation.
From Loquat.MLTTTarget.Levels Require Import LevelExpr LevelEntail LevelTerms LevelSig
  LevelCtxJudgments LevelReduction LevelNormalisation LevelLiftSteps.

(** * A step function for [PLRed] *)

Section Step.
Variable C : list cstr.

(** The side condition of a lift's step at a code of a fixed level. *)
Definition leaf_ok (e e1 e2 : lvl) : bool := andb (centails C (CEq e e1)) (centails C (CLe e1 e2)).

Definition leaf_step (e e1 e2 : lvl) (u : pterm) : option pterm :=
  if leaf_ok e e1 e2 then Some u else None.

(** The step of [pLift e1 e2 a] into its code former, if it has one. *)
Definition lift_step (e1 e2 : lvl) (a : pterm) : option pterm :=
  match a with
  | pcU e j => leaf_step e e1 e2 (pcU e2 j)
  | pcNat e => leaf_step e e1 e2 (pcNat e2)
  | pcEmpty e => leaf_step e e1 e2 (pcEmpty e2)
  | pcUnit e => leaf_step e e1 e2 (pcUnit e2)
  | pcBool e => leaf_step e e1 e2 (pcBool e2)
  | pcProd a b => Some (pcProd (pLift e1 e2 a) (pLift e1 e2 b))
  | pcSig a b => Some (pcSig (pLift e1 e2 a) (pLift e1 e2 b))
  | pcId a x y => Some (pcId (pLift e1 e2 a) x y)
  | pcSum a b => Some (pcSum (pLift e1 e2 a) (pLift e1 e2 b))
  | _ => None
  end.

(** The reduct of a term by [PLRed], if it has one: [PRed]'s, but under
    decodings and lifts, where a lift's step comes first. *)
Fixpoint plstep (t : pterm) : option pterm :=
  match t with
  | pEl a => el_step a (plstep a)
  | pLift e1 e2 a =>
      match lift_step e1 e2 a with
      | Some u => Some u
      | None => option_map (pLift e1 e2) (plstep a)
      end
  | _ => pstep t
  end.

Lemma lift_step_spec e1 e2 a : match lift_step e1 e2 a with
  | Some u => PLiftStep C (pLift e1 e2 a) u
  | None => forall w, PLiftStep C (pLift e1 e2 a) w -> False end.
Proof.
  destruct a; cbn [lift_step]; try (now constructor); try (intros w r; inversion r; fail).
  all: unfold leaf_step, leaf_ok; destruct (centails C (CEq _ e1)) eqn:H1, (centails C (CLe e1 e2)) eqn:H2;
    cbn [andb]; try (now constructor); intros w r; inversion r; subst; congruence.
Qed.

Lemma plstep_spec t : match plstep t with
  | Some u => PLRed C t u
  | None => forall w, PLRed C t w -> False end.
Proof.
  induction t; cbn [plstep].
  all: lazymatch goal with
    | |- context [el_step _ _] => idtac
    | |- context [lift_step _ _ _] => idtac
    | |- context [pstep ?x] =>
      pose proof (pstep_spec x) as h; destruct (pstep x);
      [now constructor | intros w r; inversion r; subst;
        first [eapply h; eassumption | match goal with p : PLiftStep _ _ _ |- _ => inversion p end]]
    end.
  - destruct t; cbn [el_step]; try (now apply plred_pred; constructor).
    all: destruct (plstep _) as [u|]; cbn [option_map]; [now apply plred_el |].
    all: intros w r; inversion r; subst;
      try match goal with
      | p : PRed (pEl _) _ |- _ => inversion p; subst; clear p
      | p : PLiftStep _ (pEl _) _ |- _ => inversion p
      end;
      eapply IHt; first [eassumption | apply plred_pred; eassumption].
  - pose proof (lift_step_spec e1 e2 t) as hl; destruct (lift_step e1 e2 t) as [u|];
      [now apply plred_lift |].
    destruct (plstep t) as [u|]; cbn [option_map]; [now apply plred_liftSubst |].
    intros w r; inversion r; subst;
      try match goal with p : PRed (pLift _ _ _) _ |- _ => inversion p; subst; clear p end;
      first [eapply hl; eassumption | eapply IHt; first [eassumption | apply plred_pred; eassumption]].
Qed.

(** [plstep]'s iterate, on fuel. *)
Fixpoint plwhnf (n : nat) (t : pterm) : pterm :=
  match n with
  | 0 => t
  | S n => match plstep t with Some u => plwhnf n u | None => t end
  end.

(** The lifts and decodings at the head, where a lift's step is. *)
Fixpoint hlifts (t : pterm) : nat :=
  match t with pEl a => hlifts a | pLift _ _ a => S (hlifts a) | _ => 0 end.

Lemma plwhnf_red n t : PLRedStar C t (plwhnf n t).
Proof.
  revert t; induction n as [|n IH]; intros t; cbn [plwhnf]; [constructor |].
  pose proof (plstep_spec t) as h; destruct (plstep t) as [u|];
    [exact (plred_step C h (IH u)) | constructor].
Qed.

Lemma plwhnf_step n t u : plstep t = Some u -> plwhnf (S n) t = plwhnf n u.
Proof. intros H; cbn [plwhnf]; rewrite H; reflexivity. Qed.

(** * Normalisation at an instance *)

(** A step's instance is one step of D5, or, for a lift's step, a
    reduction of D5, perhaps of no step, with fewer lifts at the head. *)
Lemma plred_cases s κ t u : PLRed C t u -> csat s C ->
  [pinst s κ t ⤳ pinst s κ u] + ([pinst s κ t ⤳* pinst s κ u] × (hlifts u < hlifts t)).
Proof.
  intros r Hs; induction r as [t u r|t u r|a a' r IH|e1 e2 a a' r IH].
  - left; exact (pred_inst s κ _ _ r).
  - right; split; [exact (plift_step_inst C s κ _ _ r Hs) | destruct r; cbn [hlifts]; lia].
  - destruct IH as [o | [o h]].
    + left; cbn [pinst]; now constructor.
    + right; split; [exact (redalg_el o) | cbn [hlifts]; exact h].
  - destruct IH as [o | [o h]].
    + left; cbn [pinst]; exact (lifts_red _ _ _ o).
    + right; split; [exact (lifts_star _ _ _ o) | cbn [hlifts]; lia].
Qed.

Lemma red_first {a a' x} : [a ⤳ a'] -> [a ⤳* x] -> (x = a) + [a' ⤳* x].
Proof.
  intros o r; inversion r as [|? a'' ? o' r']; subst; [left; reflexivity |].
  right; rewrite (ored_det o o'); exact r'.
Qed.

Lemma whnf_red_eq {v x} : whnf v -> [v ⤳* x] -> x = v.
Proof.
  intros hv r; inversion r as [|? ? ? o]; subst; [reflexivity |].
  exfalso; exact (whnf_nored _ _ hv o).
Qed.

(** A term whose instance reduces in D5 to a weak-head normal form, and
    so does each term whose instance is a reduct of it, reaches by
    [plstep] a term with no step. *)
Lemma plnorm_fuel s κ a v : [a ⤳* v] -> whnf v -> csat s C ->
  forall b, [a ⤳* b] -> forall t, pinst s κ t = b -> { n & plstep (plwhnf n t) = None }.
Proof.
  intros r hv Hs; induction r as [a | a a' v o r IH]; intros b rb.
  - pose proof (whnf_red_eq hv rb) as eb; subst b.
    enough (H : forall m t, hlifts t < m -> pinst s κ t = a -> { n & plstep (plwhnf n t) = None })
      by (intros t et; exact (H (S (hlifts t)) t ltac:(lia) et)).
    induction m as [|m IHm]; intros t ht et; [lia |].
    pose proof (plstep_spec t) as h; destruct (plstep t) as [u|] eqn:E; [| exists 0; exact E].
    destruct (plred_cases s κ t u h Hs) as [o | [o hl]].
    + exfalso; rewrite et in o; exact (whnf_nored _ _ hv o).
    + rewrite et in o; destruct (IHm u ltac:(lia) (whnf_red_eq hv o)) as [n Hn].
      exists (S n); rewrite (plwhnf_step n t u E); exact Hn.
  - destruct (red_first o rb) as [eb | rb']; [subst b | exact (IH hv b rb')].
    enough (H : forall m t, hlifts t < m -> pinst s κ t = a -> { n & plstep (plwhnf n t) = None })
      by (intros t et; exact (H (S (hlifts t)) t ltac:(lia) et)).
    induction m as [|m IHm]; intros t ht et; [lia |].
    pose proof (plstep_spec t) as h; destruct (plstep t) as [u|] eqn:E; [| exists 0; exact E].
    assert (Hu : { n & plstep (plwhnf n u) = None }).
    { destruct (plred_cases s κ t u h Hs) as [o' | [o' hl]]; rewrite et in o'.
      - exact (IH hv _ (redIdAlg) u (eq_sym (ored_det o o'))).
      - destruct (red_first o o') as [eu | ru]; [exact (IHm u ltac:(lia) eu) | exact (IH hv _ ru u eq_refl)]. }
    destruct Hu as [n Hn]; exists (S n); rewrite (plwhnf_step n t u E); exact Hn.
Qed.

End Step.

Section Normalisation.
Variables (Σ : psig) (C : list cstr) (Γ : list pterm).

(** At an assignment meeting the constraints, a typed term and a
    well-formed type reach by [plstep] a term with no step. *)
Theorem ptm_plwhnf t A : PTyping Σ C Γ t A -> forall s, csat s C ->
  exists n, plstep C (plwhnf C n t) = None.
Proof.
  intros D s Hs; destruct (D s Hs) as (_ & _ & _ & V0 & HV0 & _ & _ & _ & K).
  destruct (K V0 HV0 (fun _ _ h => h)) as [K'], (tm_norm K') as [[v r hv]].
  destruct (plnorm_fuel C _ _ _ _ r hv Hs _ (redIdAlg) t eq_refl) as [n Hn]; exists n; exact Hn.
Qed.

Theorem pty_plwhnf A : PWfType Σ C Γ A -> forall s, csat s C ->
  exists n, plstep C (plwhnf C n A) = None.
Proof.
  intros D s Hs; destruct (D s Hs) as (_ & _ & V0 & HV0 & _ & _ & K).
  destruct (K V0 HV0 (fun _ _ h => h)) as [K'], (ty_norm K') as [[v r hv]].
  destruct (plnorm_fuel C _ _ _ _ r hv Hs _ (redIdAlg) A eq_refl) as [n Hn]; exists n; exact Hn.
Qed.

End Normalisation.

(** * Examples *)

(** A lift of [ℕ] at [u] to [max(u, v)] steps to [ℕ] there; to [v] it
    has no step, since [u ≤ v] does not hold at every assignment. *)
Example plstep_lift_nat :
  plstep nil (pLift (LVar 0) (LMax (LVar 0) (LVar 1)) (pcNat (LVar 0)))
  = Some (pcNat (LMax (LVar 0) (LVar 1))).
Proof. vm_compute; reflexivity. Qed.

Example plstep_lift_nat_stuck : plstep nil (pLift (LVar 0) (LVar 1) (pcNat (LVar 0))) = None.
Proof. vm_compute; reflexivity. Qed.
