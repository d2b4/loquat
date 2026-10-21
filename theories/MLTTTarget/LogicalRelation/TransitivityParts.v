(** The facts that the induction proving transitivity of D5's logical
    relation gives about the parts of two composable dependent products
    or sums: the statement of transitivity for one derivation, and from
    it the facts that the cases in TransitivityParam ask for, with the
    derivations of the composed type's domain and codomains.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Transitivity.v at commit 9ca549d, its
    record trans, its factor lemma and transPolyRed.
    The file is D3's MLTTUniverses.LogicalRelation.TransitivityParts,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def,
    MLTTTarget.LogicalRelation.Irrelevance,
    MLTTTarget.LogicalRelation.Symmetry,
    MLTTTarget.LogicalRelation.TransitivityCases,
    MLTTTarget.LogicalRelation.TransitivityParam.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Irrelevance Symmetry
  TransitivityCases TransitivityParam.

Section TransitivityParts.
  Context `{GenericTypingProperties}.

  (** What transitivity says of a first derivation at level [l]. *)
  Definition TransAt (l : nat) (Γ : context) (A B : term)
    (R : term -> term -> Prop) : Prop :=
    forall l' C R', LogRel l' Γ B C R' ->
      LogRel l Γ A C R /\ (forall t u v, R t u -> R' u v -> R t v).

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
      LogRel l Δ (codL P)[a .: (ρ >> tRel)] (codR P)[b .: (ρ >> tRel)]
        (RB Δ ρ a b)) ->
    (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RA Δ ρ a b ->
      TransAt l Δ (codL P)[a .: (ρ >> tRel)] (codR P)[b .: (ρ >> tRel)]
        (RB Δ ρ a b)) ->
    (forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
      LogRel l' Δ (domL P')⟨ρ⟩ (domR P')⟨ρ⟩ (RA' Δ ρ)) ->
    (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RA' Δ ρ a b ->
      LogRel l' Δ (codL P')[a .: (ρ >> tRel)] (codR P')[b .: (ρ >> tRel)]
        (RB' Δ ρ a b)) ->
    ParamTrans RA RA' RB RB' /\
    (forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
      LogRel l Δ (domL P)⟨ρ⟩ (domR P')⟨ρ⟩ (RA Δ ρ)) /\
    (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RA Δ ρ a b ->
      LogRel l Δ (codL P)[a .: (ρ >> tRel)] (codR P')[b .: (ρ >> tRel)]
        (RB Δ ρ a b)).
  Proof.
    intros hdom ihdom hcod ihcod hdom' hcod'.
    rewrite eD in hdom'; rewrite eC in hcod'.
    pose proof (fun Δ ρ hΔ => ihdom Δ ρ hΔ l' _ _ (hdom' Δ ρ hΔ)) as hdomAC.
    assert (hA : forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> RelEquiv (RA Δ ρ) (RA' Δ ρ))
      by (intros Δ ρ hΔ; exact (LogRel_irrel_right (proj1 (hdomAC Δ ρ hΔ))
        (hdom' Δ ρ hΔ))).
    assert (hArefl : forall Δ (ρ : Δ ≤ Γ) a b, [|- Δ] -> RA Δ ρ a b -> RA Δ ρ a a)
      by (intros Δ ρ a b hΔ hab;
        exact (proj2 (ihdom Δ ρ hΔ l _ _ (LogRel_sym (hdom Δ ρ hΔ))) a b a hab hab)).
    assert (hBirr : forall Δ (ρ : Δ ≤ Γ) a b b', [|- Δ] -> RA Δ ρ a b ->
      RA Δ ρ a b' -> RelEquiv (RB Δ ρ a b) (RB Δ ρ a b'))
      by (intros Δ ρ a b b' hΔ hab hab';
        exact (LogRel_irrel (hcod Δ a b ρ hΔ hab) (hcod Δ a b' ρ hΔ hab'))).
    assert (hcodAC : forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RA Δ ρ a b ->
      LogRel l Δ (codL P)[a .: (ρ >> tRel)] (codR P')[b .: (ρ >> tRel)]
        (RB Δ ρ a b)).
    { intros Δ a b ρ hΔ hab.
      pose proof (hArefl Δ ρ a b hΔ hab) as haa.
      eapply LR_rel_equiv; [|exact (hBirr Δ ρ a a b hΔ haa hab)].
      exact (proj1 (ihcod Δ a a ρ hΔ haa l' _ _
        (hcod' Δ a b ρ hΔ (proj1 (hA Δ ρ hΔ a b) hab)))). }
    split; [|split; [intros Δ ρ hΔ; exact (proj1 (hdomAC Δ ρ hΔ))|exact hcodAC]].
    constructor.
    - exact hA.
    - exact hArefl.
    - intros Δ ρ a b c hΔ; exact (proj2 (hdomAC Δ ρ hΔ) a b c).
    - intros Δ ρ a b hΔ hab.
      exact (LogRel_irrel_right (hcodAC Δ a b ρ hΔ hab)
        (hcod' Δ a b ρ hΔ (proj1 (hA Δ ρ hΔ a b) hab))).
    - exact hBirr.
    - intros Δ ρ a b c x y z hΔ hab hbc.
      exact (proj2 (ihcod Δ a b ρ hΔ hab l' _ _ (hcod' Δ b c ρ hΔ hbc)) x y z).
  Qed.

End TransitivityParts.
