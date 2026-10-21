(** The cases of D5's logical relation for the unit type, booleans and
    binary sums under a well-formed weakening: the reducibility data of
    each case, and its term relation, weakened.

    Source: Written here, in the form of D5's
    MLTTTarget.LogicalRelation.WeakeningCases (after LogRel-Coq at
    commit 9ca549d): unit as the empty type, booleans as the natural
    numbers, and sums as identity types, whose summands' relations are
    given weakened as the carrier's is.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.

Section WeakeningCasesUnitBoolSum.
  Context `{GenericTypingProperties}.

  Variables (Γ Δ : context) (ρ : Δ ≤ Γ) (wfΔ : [|- Δ]).

  (** ** The unit type *)

  Definition UnitRedTy_wk {A B} (h : UnitRedTy Γ A B) :
    UnitRedTy Δ A⟨ρ⟩ B⟨ρ⟩ :=
    {| UnitRedTy_redL := redtywf_wk ρ wfΔ (UnitRedTy_redL _ _ _ h);
       UnitRedTy_redR := redtywf_wk ρ wfΔ (UnitRedTy_redR _ _ _ h) |}.

  Lemma isLRUnit_wk {n} : isLRUnit Γ n -> isLRUnit Δ n⟨ρ⟩.
  Proof.
    intros [|n' tyn hn]; constructor;
      [exact (ty_wk ρ wfΔ tyn)|exact (convneu_wk ρ wfΔ hn)].
  Qed.

  Lemma UnitRedTmEq_wk {t u} :
    UnitRedTmEq Γ t u -> UnitRedTmEq Δ t⟨ρ⟩ u⟨ρ⟩.
  Proof.
    intros [nfL nfR redL redR unitL unitR].
    exact (Build_UnitRedTmEq _ _ _ nfL⟨ρ⟩ nfR⟨ρ⟩ (redtmwf_wk ρ wfΔ redL)
      (redtmwf_wk ρ wfΔ redR) (isLRUnit_wk unitL) (isLRUnit_wk unitR)).
  Qed.

  (** ** Booleans *)

  Definition BoolRedTy_wk {A B} (h : BoolRedTy Γ A B) :
    BoolRedTy Δ A⟨ρ⟩ B⟨ρ⟩ :=
    {| BoolRedTy_redL := redtywf_wk ρ wfΔ (BoolRedTy_redL _ _ _ h);
       BoolRedTy_redR := redtywf_wk ρ wfΔ (BoolRedTy_redR _ _ _ h) |}.

  Lemma BoolRedTmEq_wk {t u} :
    BoolRedTmEq Γ t u -> BoolRedTmEq Δ t⟨ρ⟩ u⟨ρ⟩.
  Proof.
    intros [nfL nfR redL redR eq prop].
    apply (Build_BoolRedTmEq _ _ _ nfL⟨ρ⟩ nfR⟨ρ⟩ (redtmwf_wk ρ wfΔ redL)
      (redtmwf_wk ρ wfΔ redR) (convtm_wk ρ wfΔ eq)).
    destruct prop as [| |n n' tyn tyn' hn]; constructor;
      [exact (ty_wk ρ wfΔ tyn)|exact (ty_wk ρ wfΔ tyn')
      |exact (convneu_wk ρ wfΔ hn)].
  Qed.

  (** ** Binary sums *)

  Definition SumRedTy_wk {A B} (SA : SumRedTy Γ A B) : SumRedTy Δ A⟨ρ⟩ B⟨ρ⟩ :=
    {| SumRedTy_redL := redtywf_wk ρ wfΔ (SumRedTy_redL _ _ _ SA);
       SumRedTy_redR := redtywf_wk ρ wfΔ (SumRedTy_redR _ _ _ SA);
       SumRedTy_eq := convty_wk ρ wfΔ (SumRedTy_eq _ _ _ SA) |}.

  Lemma SumRedTmEq_wk {A B} (SA : SumRedTy Γ A B)
    (RL RL' RR RR' : term -> term -> Prop) :
    (forall a b, RL a b -> RL' a⟨ρ⟩ b⟨ρ⟩) ->
    (forall a b, RR a b -> RR' a⟨ρ⟩ b⟨ρ⟩) ->
    forall t u, SumRedTmEq SA RL RR t u ->
      SumRedTmEq (SumRedTy_wk SA) RL' RR' t⟨ρ⟩ u⟨ρ⟩.
  Proof.
    intros hRL hRR t u [nfL nfR redL redR eq prop].
    econstructor; [exact (redtmwf_wk ρ wfΔ redL)|exact (redtmwf_wk ρ wfΔ redR)
      |exact (convtm_wk ρ wfΔ eq)|].
    destruct prop as [A' A'' B' B'' a a' hA' hA'' hB' hB'' eA eA' eB eB' ha
      |A' A'' B' B'' b b' hA' hA'' hB' hB'' eA eA' eB eB' hb
      |n n' tyn tyn' hn].
    1,2: constructor; cbn; [exact (wft_wk ρ wfΔ hA')|exact (wft_wk ρ wfΔ hA'')
      |exact (wft_wk ρ wfΔ hB')|exact (wft_wk ρ wfΔ hB'')
      |exact (convty_wk ρ wfΔ eA)|exact (convty_wk ρ wfΔ eA')
      |exact (convty_wk ρ wfΔ eB)|exact (convty_wk ρ wfΔ eB')|].
    - apply hRL; exact ha.
    - apply hRR; exact hb.
    - constructor; [exact (ty_wk ρ wfΔ tyn)|exact (ty_wk ρ wfΔ tyn')
        |exact (convneu_wk ρ wfΔ hn)].
  Qed.

End WeakeningCasesUnitBoolSum.
