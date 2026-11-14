(** The facts that the induction proving transitivity of the
    Prop-valued logical relations of D3 and D5 gives about the parts of
    two composable dependent products or sums, generic over the terms
    and over the relation: the statement of transitivity for one
    derivation, and from it the facts that [ParamTrans] asks for, with
    the derivations of the composed type's domain and codomains. The
    relation's irrelevance on either side, its symmetry and its closure
    under equivalent term relations are hypotheses, which each system
    proves of its own relation.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Transitivity.v at commit 9ca549d, its
    record trans, its factor lemma and transPolyRed. Moved here from the
    copies of D3's LogicalRelation/TransitivityParts.v in MLTTUniverses
    and MLTTTarget, with the terms and the relation made parameters.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import JudgmentNotations
  LogRelPreludeProp LogRelPiProp LogRelTransitivityParamProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RawWeakening WellWeakening.
Import UnscopedNotations.

Section TransitivityParts.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}.

  (** The relation, at a level, between two types in a context, with
      its term relation. *)
  Variable LogRel : nat -> list term -> term -> term -> (term -> term -> Prop) -> Prop.

  (** What transitivity says of a first derivation at level [l]. *)
  Definition TransAt (l : nat) (Γ : list term) (A B : term)
    (R : term -> term -> Prop) : Prop :=
    forall l' C R', LogRel l' Γ B C R' ->
      LogRel l Γ A C R /\ (forall t u v, R t u -> R' u v -> R t v).

  Hypothesis LogRel_irrel : forall l l' Γ A B B' R R',
    LogRel l Γ A B R -> LogRel l' Γ A B' R' -> RelEquiv R R'.
  Hypothesis LogRel_irrel_right : forall l l' Γ A A' B R R',
    LogRel l Γ A B R -> LogRel l' Γ A' B R' -> RelEquiv R R'.
  Hypothesis LogRel_sym : forall l Γ A B R,
    LogRel l Γ A B R -> LogRel l Γ B A (fun t u => R u t).
  Hypothesis LogRel_rel_equiv : forall l Γ A B R R',
    LogRel l Γ A B R -> RelEquiv R R' -> LogRel l Γ A B R'.

  (** The domains and codomains of two composable Π or Σ types give the
      facts [ParamTrans] asks for, and the derivations of the composed
      type's parts. *)
  Lemma param_trans {l l' T Γ A B C} (P : ParamRedTy T Γ A B)
    (P' : ParamRedTy T Γ B C) (RA RA' : DomRel Γ) (RB RB' : CodRel Γ)
    (eD : domL P' = domR P) (eC : codL P' = codR P) :
    (forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
      LogRel l Δ (domL P)⟨ρ⟩ (domR P)⟨ρ⟩ (RA Δ ρ)) ->
    (forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
      TransAt l Δ (domL P)⟨ρ⟩ (domR P)⟨ρ⟩ (RA Δ ρ)) ->
    (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RA Δ ρ a b ->
      LogRel l Δ (codL P)[a .: (ρ >> ids)] (codR P)[b .: (ρ >> ids)]
        (RB Δ ρ a b)) ->
    (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RA Δ ρ a b ->
      TransAt l Δ (codL P)[a .: (ρ >> ids)] (codR P)[b .: (ρ >> ids)]
        (RB Δ ρ a b)) ->
    (forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
      LogRel l' Δ (domL P')⟨ρ⟩ (domR P')⟨ρ⟩ (RA' Δ ρ)) ->
    (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RA' Δ ρ a b ->
      LogRel l' Δ (codL P')[a .: (ρ >> ids)] (codR P')[b .: (ρ >> ids)]
        (RB' Δ ρ a b)) ->
    ParamTrans RA RA' RB RB' /\
    (forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
      LogRel l Δ (domL P)⟨ρ⟩ (domR P')⟨ρ⟩ (RA Δ ρ)) /\
    (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RA Δ ρ a b ->
      LogRel l Δ (codL P)[a .: (ρ >> ids)] (codR P')[b .: (ρ >> ids)]
        (RB Δ ρ a b)).
  Proof.
    intros hdom ihdom hcod ihcod hdom' hcod'.
    rewrite eD in hdom'; rewrite eC in hcod'.
    pose proof (fun Δ ρ hΔ => ihdom Δ ρ hΔ l' _ _ (hdom' Δ ρ hΔ)) as hdomAC.
    assert (hA : forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> RelEquiv (RA Δ ρ) (RA' Δ ρ))
      by (intros Δ ρ hΔ; exact (LogRel_irrel_right _ _ _ _ _ _ _ _
        (proj1 (hdomAC Δ ρ hΔ)) (hdom' Δ ρ hΔ))).
    assert (hArefl : forall Δ (ρ : Δ ≤ Γ) a b, [|- Δ] -> RA Δ ρ a b -> RA Δ ρ a a)
      by (intros Δ ρ a b hΔ hab;
        exact (proj2 (ihdom Δ ρ hΔ l _ _ (LogRel_sym _ _ _ _ _ (hdom Δ ρ hΔ))) a b a
          hab hab)).
    assert (hBirr : forall Δ (ρ : Δ ≤ Γ) a b b', [|- Δ] -> RA Δ ρ a b ->
      RA Δ ρ a b' -> RelEquiv (RB Δ ρ a b) (RB Δ ρ a b'))
      by (intros Δ ρ a b b' hΔ hab hab';
        exact (LogRel_irrel _ _ _ _ _ _ _ _ (hcod Δ a b ρ hΔ hab) (hcod Δ a b' ρ hΔ hab'))).
    assert (hcodAC : forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RA Δ ρ a b ->
      LogRel l Δ (codL P)[a .: (ρ >> ids)] (codR P')[b .: (ρ >> ids)]
        (RB Δ ρ a b)).
    { intros Δ a b ρ hΔ hab.
      pose proof (hArefl Δ ρ a b hΔ hab) as haa.
      eapply LogRel_rel_equiv; [|exact (hBirr Δ ρ a a b hΔ haa hab)].
      exact (proj1 (ihcod Δ a a ρ hΔ haa l' _ _
        (hcod' Δ a b ρ hΔ (proj1 (hA Δ ρ hΔ a b) hab)))). }
    split; [|split; [intros Δ ρ hΔ; exact (proj1 (hdomAC Δ ρ hΔ))|exact hcodAC]].
    constructor.
    - exact hA.
    - exact hArefl.
    - intros Δ ρ a b c hΔ; exact (proj2 (hdomAC Δ ρ hΔ) a b c).
    - intros Δ ρ a b hΔ hab.
      exact (LogRel_irrel_right _ _ _ _ _ _ _ _ (hcodAC Δ a b ρ hΔ hab)
        (hcod' Δ a b ρ hΔ (proj1 (hA Δ ρ hΔ a b) hab))).
    - exact hBirr.
    - intros Δ ρ a b c x y z hΔ hab hbc.
      exact (proj2 (ihcod Δ a b ρ hΔ hab l' _ _ (hcod' Δ b c ρ hΔ hbc)) x y z).
  Qed.

End TransitivityParts.
