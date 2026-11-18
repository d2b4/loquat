(** Inversions of the term relation of an inductive family in the
    logical relation of D5-Ind, generic over the terms: the normal forms
    it relates are weak-head normal; a neutral is related to a
    well-typed neutral only; and a constructor to the same constructor
    only, with the parts the relation asks, its arguments split where
    the constructor's non-recursive ones end. They take the facts of
    the terms they use as hypotheses: constructors are injective, and a
    constructor is a weak-head normal form and no neutral.

    Source: Written here, following LibLogRel's IdPropEq_whnf
    (LibLogRel/LogRelTransitivityCasesProp.v, adapted from LogRel-Coq
    at commit 9ca549d) and the inversions in the proof of its
    IdPropEq_trans, for the relation of Families/LogRelIndTm.v
    (docs/plans/d5-families.md, part (i5b)).

    System: MLTTTarget (row D5-Ind). Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List CRelationClasses.
From Loquat.LibLogRel Require Import TermFormers JudgmentNotations
  ConvNeuBaseProperties GenericDeterminism.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws WellWeakening.
From Loquat.MLTTTarget.Families Require Import Schema Congruence LogRelTele LogRelInd
  LogRelIndTm.

Section IndInv.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {isType whne : term -> Type} {red : term -> term -> Set}
  {whnf : term -> Set}
  {Ind : HasInd term} {Con : HasCon term} {App : HasApp term}
  `{ta : tag} `{!WfContext term ta} `{!WfType term ta} `{!RedType term ta}
  `{!ConvType term ta} `{!Typing term ta} `{!ConvNeuConv term ta}
  `{!ConvTerm term ta} `{!RedTerm term ta}
  `{!ConvNeuBaseProperties (term := term) (whne := whne) (ta := ta)}
  `{!WhRedLaws isType whnf whne red}
  {Γ : list term}.

(** Constructors are injective, and a constructor is a weak-head normal
    form and no neutral. *)
Hypothesis Con_inj : forall d k ps xs d' k' ps' xs', Con d k ps xs = Con d' k' ps' xs' ->
  d = d' /\ k = k' /\ ps = ps' /\ xs = xs'.
Hypothesis whnf_Con : forall d k ps xs, whnf (Con d k ps xs).
Hypothesis whne_Con : forall d k ps xs, whne (Con d k ps xs) -> False.

(** Lists of one length appended are equal when their appendings are. *)
Lemma app_eq_length {X : Type} (a b c e : list X) :
  length a = length c -> a ++ b = c ++ e -> a = c /\ b = e.
Proof.
  revert c; induction a as [|x a IH]; intros [|y c] hl he; cbn in *; try discriminate.
  - split; [reflexivity|exact he].
  - injection hl as hl; injection he as -> he.
    destruct (IH c hl he) as [-> ->]; split; reflexivity.
Qed.

(** The normal forms the relation relates are weak-head normal. *)
Lemma IndPropEq_whnf {d0 D0 ps0 RI0 RA0 RD0 Δ} {ρ : Δ ≤ Γ} {is u v} :
  IndPropEq (Con := Con) (App := App) d0 D0 ps0 RI0 RA0 RD0 Δ ρ is u v ->
  inhabited (whnf u) /\ inhabited (whnf v).
Proof.
  intros h; destruct h as [|Δ1 ρ1 is1 n n' tn tn' hnn]; split; constructor;
    try apply whnf_Con.
  - apply whnf_of_whne; exact (convneu_whne hnn).
  - apply whnf_of_whne; exact (convneu_whne (symmetry hnn)).
Qed.

(** A neutral is related to a well-typed neutral only. *)
Lemma IndPropEq_ne_inv {d0 D0 ps0 RI0 RA0 RD0 Δ} {ρ : Δ ≤ Γ} {is u v} :
  IndPropEq (Con := Con) (App := App) d0 D0 ps0 RI0 RA0 RD0 Δ ρ is u v -> whne u ->
  inhabited [Δ |- v : tyAt d0 ps0 ρ is] /\ inhabited [Δ |- u ~ v : tyAt d0 ps0 ρ is].
Proof.
  intros h; destruct h; intros w.
  - exfalso; exact (whne_Con _ _ _ _ w).
  - split; constructor; assumption.
Qed.

(** A constructor is related to the same constructor only, with the
    parts the relation asks. *)
Lemma IndPropEq_con_inv {d0 D0 ps0 RI0 RA0 RD0 Δ} {ρ : Δ ≤ Γ} {is u v} :
  IndPropEq (Con := Con) (App := App) d0 D0 ps0 RI0 RA0 RD0 Δ ρ is u v ->
  forall k c ps xs ys, u = Con d0 k ps (xs ++ ys) -> nth_error (d_ctors D0) k = Some c ->
  length xs = length (c_args c) ->
  exists ps' xs' ys', v = Con d0 k ps' (xs' ++ ys') /\
    inhabited (tele_conv Δ nil ps' (map (ren1 ρ) ps0) (d_pars D0)) /\
    PreRel (RA0 k) ρ xs xs' /\
    (forall Δ' (ρ' : Δ' ≤ Δ), [ |- Δ' ] ->
      PreRel (RA0 k) (ρ' ∘w ρ) (map (ren1 ρ') xs) (map (ren1 ρ') xs')) /\
    PreRel RI0 ρ is (map (subst1 (inst_at ρ ps0 xs')) (c_ret c)) /\
    length ys' = length (c_recs c) /\
    (forall r ix, nth_error (c_recs c) r = Some (None, ix) ->
      IndRedTmEq d0 D0 ps0 RI0 RA0 RD0 Δ ρ (map (subst1 (inst_at ρ ps0 xs)) ix)
        (nth r ys fam_dflt) (nth r ys' fam_dflt)) /\
    (forall r T ix, nth_error (c_recs c) r = Some (Some T, ix) ->
      forall Δ' (ρ' : Δ' ≤ Δ) a a', [ |- Δ' ] ->
      RD0 k r Δ' (ρ' ∘w ρ) (map (ren1 ρ') xs) (map (ren1 ρ') xs') a a' ->
      IndRedTmEq d0 D0 ps0 RI0 RA0 RD0 Δ' (ρ' ∘w ρ)
        (map (subst1 (inst_at (ρ' ∘w ρ) ps0 (map (ren1 ρ') xs ++ a :: nil))) ix)
        (App (ren1 ρ' (nth r ys fam_dflt)) a) (App (ren1 ρ' (nth r ys' fam_dflt)) a')).
Proof.
  intros h; destruct h as [Δ1 ρ1 is1 k0 c0 ps0' ps1 xs0 xs1 ys0 ys1 hc0 pL pR aRel aWk aLen
      rL rR lL lR fin inf|Δ1 ρ1 is1 n n' tn tn' hnn].
  - intros k c ps xs ys eu hc hl.
    destruct (Con_inj _ _ _ _ _ _ _ _ eu) as (_ & ek & eps & exs); subst k0 ps0'.
    rewrite hc in hc0; injection hc0 as ec; subst c0.
    destruct (app_eq_length _ _ _ _ (eq_trans aLen (eq_sym hl)) exs) as [-> ->].
    exists ps1, xs1, ys1; split; [reflexivity|split; [exact (inhabits pR)|]].
    split; [exact aRel|split; [exact aWk|split; [exact rR|split; [exact lR|]]]].
    split; [exact fin|exact inf].
  - intros k c ps xs ys eu; subst n; exfalso; exact (whne_Con _ _ _ _ (convneu_whne hnn)).
Qed.

End IndInv.
