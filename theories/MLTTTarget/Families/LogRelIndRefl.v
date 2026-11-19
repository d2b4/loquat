(** Reflexivity of the family's case of the logical relation of D5-Ind,
    generic over the terms: a term related to another at the case is
    related to itself, by symmetry (Families/LogRelIndSym.v), then
    transitivity (Families/LogRelIndTrans.v) of the data with its own
    swap, whose composite is the data's left side. The relation depends
    on the left type only, as D5's do, so the term on the right is
    related to itself at the swapped data, by this lemma there; the
    hypotheses are those of the two laws, the second type's relations
    being the flipped ones.

    Source: Written here, following LibLogRel's reflexivity of a partial
    equivalence from its symmetry and transitivity (lrefl,
    LibLogRel/Utils.v), from LogRel-Coq at commit 9ca549d, for the
    relation of Families/LogRelIndTm.v (docs/plans/d5-families.md, part
    (i5b)).

    System: MLTTTarget (row D5-Ind). Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibLogRel Require Import TermFormers JudgmentNotations
  TypingBaseProperties ConvTypeBaseProperties ConvTermBaseProperties
  ConvNeuBaseProperties RedTermBaseProperties GenericDeterminism LogRelPreludeProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws WellWeakening.
From Loquat.MLTTTarget.Families Require Import Schema Congruence LogRelTele LogRelInd
  LogRelIndTm LogRelIndIrr LogRelIndSym LogRelIndTrans.

Section IndRefl.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {isType whne : term -> Type} {red : term -> term -> Set}
  {whnf : term -> Set}
  {Ind : HasInd term} {Con : HasCon term} {App : HasApp term}
  `{ta : tag}
  `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
  `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
  `{!RedType term ta} `{!RedTerm term ta}
  `{!TypingBaseProperties (term := term) (ta := ta)}
  `{!ConvTypeBaseProperties (term := term) (ta := ta)}
  `{!ConvTermBaseProperties (term := term) (ta := ta)}
  `{!ConvNeuBaseProperties (term := term) (whne := whne) (ta := ta)}
  `{!RedTermBaseProperties (term := term) (red := red) (ta := ta)}
  `{!WhRedLaws isType whnf whne red}
  (Σ : fsig term).

(** Transitivity's assumptions on the terms. *)
Hypothesis Ind_inj : forall d ps is d' ps' is', Ind d ps is = Ind d' ps' is' ->
  d = d' /\ ps = ps' /\ is = is'.
Hypothesis Con_inj : forall d k ps xs d' k' ps' xs', Con d k ps xs = Con d' k' ps' xs' ->
  d = d' /\ k = k' /\ ps = ps' /\ xs = xs'.
Hypothesis whnf_Con : forall d k ps xs, whnf (Con d k ps xs).
Hypothesis whne_Con : forall d k ps xs, whne (Con d k ps xs) -> False.

Section Refl.

Variables (Γ : list term) (A B : term) (IA : IndRedTy Σ Γ A B)
  (RI : TeleRel Γ) (RA : nat -> TeleRel Γ) (RD : nat -> nat -> TeleRel Γ)
  (L : RedRel term).

Let d := IndRedTy_dec IA.
Let D := IndRedTy_decl IA.
Let psL := IndRedTy_parsL IA.
Let psR := IndRedTy_parsR IA.

Hypotheses (hAd : IndRedAdequate IA RI RA RD L) (hret : RetLen D).

(** The lists related along the index telescope, and along each
    constructor's arguments, form partial equivalences below the
    telescopes' lengths. *)
Hypothesis hIsym : forall Δ (ρ : Δ ≤ Γ) a b, [ |- Δ ] -> length a <= length (d_idx D) ->
  PreRel RI ρ a b -> PreRel RI ρ b a.
Hypothesis hItrans : forall Δ (ρ : Δ ≤ Γ) a b c, [ |- Δ ] -> length a <= length (d_idx D) ->
  PreRel RI ρ a b -> PreRel RI ρ b c -> PreRel RI ρ a c.
Hypothesis hAsym : forall k c Δ (ρ : Δ ≤ Γ) a b, nth_error (d_ctors D) k = Some c ->
  [ |- Δ ] -> length a <= length (c_args c) -> PreRel (RA k) ρ a b -> PreRel (RA k) ρ b a.
Hypothesis hAtrans : forall k c Δ (ρ : Δ ≤ Γ) a b e, nth_error (d_ctors D) k = Some c ->
  [ |- Δ ] -> length a <= length (c_args c) ->
  PreRel (RA k) ρ a b -> PreRel (RA k) ρ b e -> PreRel (RA k) ρ a e.

(** An infinitary argument's domain relation does not depend on the
    right prefix and is reflexive on the left; and it is symmetric, its
    prefixes moved along related ones. *)
Hypothesis hDrefl : forall k c r T ix Δ (ρ : Δ ≤ Γ) xs xs' xs'' a a',
  nth_error (d_ctors D) k = Some c -> nth_error (c_recs c) r = Some (Some T, ix) ->
  [ |- Δ ] -> length xs = length (c_args c) ->
  PreRel (RA k) ρ xs xs' -> PreRel (RA k) ρ xs xs'' ->
  RD k r Δ ρ xs xs'' a a' -> RD k r Δ ρ xs xs' a a.
Hypothesis hDsym : forall k c r T ix Δ (ρ : Δ ≤ Γ) xs xs' xs'' a a',
  nth_error (d_ctors D) k = Some c -> nth_error (c_recs c) r = Some (Some T, ix) ->
  [ |- Δ ] -> length xs = length (c_args c) ->
  PreRel (RA k) ρ xs xs' -> PreRel (RA k) ρ xs'' xs' ->
  RD k r Δ ρ xs xs'' a a' -> RD k r Δ ρ xs'' xs' a' a.
(** The family's former at related indices is convertible from left to
    right, and the left and right parameters convert both ways. *)
Hypothesis hconvTy : forall Δ (ρ : Δ ≤ Γ) is is', [ |- Δ ] -> PreRel RI ρ is is' ->
  [Δ |- tyAt d psL ρ is ≅ tyAt d psR ρ is'].
Hypothesis hparLR : forall Δ (ρ : Δ ≤ Γ) qs, [ |- Δ ] ->
  tele_conv Δ nil qs (map (ren1 ρ) psL) (d_pars D) ->
  tele_conv Δ nil qs (map (ren1 ρ) psR) (d_pars D).
Hypothesis hparRL : forall Δ (ρ : Δ ≤ Γ) qs, [ |- Δ ] ->
  tele_conv Δ nil qs (map (ren1 ρ) psR) (d_pars D) ->
  tele_conv Δ nil qs (map (ren1 ρ) psL) (d_pars D).

(** The flipped relations relate the lists the relations do, as
    transitivity asks of the second type's. *)
Lemma idx_flip_equiv Δ (ρ : Δ ≤ Γ) a b : [ |- Δ ] -> length a <= length (d_idx D) ->
  PreRel RI ρ a b <-> PreRel (TeleFlip RI) ρ a b.
Proof.
  intros hΔ hl; split; intros h.
  - apply PreRel_flip, hIsym; assumption.
  - pose proof (PreRel_flip _ _ _ _ h) as h'; cbn in h'.
    apply hIsym; [exact hΔ| |exact h'].
    rewrite <- (PreRel_length _ _ _ _ h); exact hl.
Qed.

Lemma arg_flip_equiv k c Δ (ρ : Δ ≤ Γ) a b : nth_error (d_ctors D) k = Some c ->
  [ |- Δ ] -> length a <= length (c_args c) ->
  PreRel (RA k) ρ a b <-> PreRel (RAs Γ RA k) ρ a b.
Proof.
  intros hc hΔ hl; split; intros h.
  - apply PreRel_flip, (hAsym k c); assumption.
  - pose proof (PreRel_flip _ _ _ _ h) as h'; cbn in h'.
    apply (hAsym k c); [exact hc|exact hΔ| |exact h'].
    rewrite <- (PreRel_length _ _ _ _ h); exact hl.
Qed.

Lemma dom_flip k c r T ix Δ (ρ : Δ ≤ Γ) xs xs' xs'' a a' :
  nth_error (d_ctors D) k = Some c -> nth_error (c_recs c) r = Some (Some T, ix) ->
  [ |- Δ ] -> length xs = length (c_args c) ->
  PreRel (RA k) ρ xs xs' -> PreRel (RAs Γ RA k) ρ xs' xs'' ->
  RD k r Δ ρ xs xs'' a a' -> RDs Γ RD k r Δ ρ xs' xs'' a a'.
Proof.
  intros hc hr hΔ hl h h' hd; pose proof (PreRel_flip _ _ _ _ h') as h''; cbn in h''.
  exact (hDsym k c r T ix Δ ρ xs xs' xs'' a a' hc hr hΔ hl h h'' hd).
Qed.

(** A term related at the case is related to itself. *)
Lemma IndRedTmEqTop_lrefl t u : [ |- Γ ] ->
  IndRedTmEqTop (Con := Con) (App := App) IA RI RA RD t u ->
  IndRedTmEqTop (Con := Con) (App := App) IA RI RA RD t t.
Proof.
  intros hΓ h.
  pose proof (IndRedTmEqTop_sym Σ Γ A B IA RI RA RD L hAd hret hIsym hItrans hAsym hAtrans
    hconvTy hparLR t u hΓ h) as h'.
  exact (IndRedTmEqTop_trans Σ Ind_inj Con_inj whnf_Con whne_Con Γ A B A IA
    (IndRedTy_sym Σ IA) eq_refl RI (TeleFlip RI) RA (RAs Γ RA) RD (RDs Γ RD) L
    hIsym hItrans idx_flip_equiv hAsym hAtrans arg_flip_equiv hDrefl dom_flip
    hAd hret hconvTy hparRL t u t hΓ h h').
Qed.

End Refl.

End IndRefl.
