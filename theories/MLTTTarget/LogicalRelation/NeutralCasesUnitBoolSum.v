(** The reflection of neutrals into D5's logical relation at the unit
    type, booleans and binary sums: convertible neutrals of such a type
    are related by its term relation.

    Source: Written here, in the form of D5's
    MLTTTarget.LogicalRelation.NeutralCases (after LogRel-Coq at commit
    9ca549d): unit as the empty type, booleans as the natural numbers,
    and sums as identity types.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def,
    MLTTTarget.LogicalRelation.Reduction,
    MLTTTarget.LogicalRelation.NeutralCases.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Reduction
  NeutralCases.

Section NeutralCasesUnitBoolSum.
  Context `{GenericTypingProperties}.

  (** A neutral of the unit type is related to every other: each is
      related to itself. *)
  Lemma UnitRedTmEq_reflect {Γ A} :
    [Γ |- A :⤳*: tUnit] -> Reflects Γ A (UnitRedTmEq Γ).
  Proof.
    intros redA n n' _ _ tyn tyn' h.
    assert (hA : [Γ |- A ≅ tUnit])
      by (eapply red_whnf_conv; [exact redA|];
        eapply convty_unit, wfc_wft, tyr_wf_l, redA).
    pose proof (ty_conv tyn hA) as hn; pose proof (ty_conv tyn' hA) as hn'.
    pose proof (convneu_conv h hA) as hc.
    apply (Build_UnitRedTmEq _ _ _ n n' (redtmwf_refl hn) (redtmwf_refl hn')).
    - constructor; [exact hn|etransitivity; [exact hc|symmetry; exact hc]].
    - constructor; [exact hn'|etransitivity; [symmetry; exact hc|exact hc]].
  Qed.

  Lemma BoolRedTmEq_reflect {Γ A} :
    [Γ |- A :⤳*: tBool] -> Reflects Γ A (BoolRedTmEq Γ).
  Proof.
    intros redA n n' _ _ tyn tyn' h.
    assert (hA : [Γ |- A ≅ tBool])
      by (eapply red_whnf_conv; [exact redA|];
        eapply convty_bool, wfc_wft, tyr_wf_l, redA).
    pose proof (ty_conv tyn hA) as hn; pose proof (ty_conv tyn' hA) as hn'.
    pose proof (convneu_conv h hA) as hc.
    apply (Build_BoolRedTmEq _ _ _ n n' (redtmwf_refl hn) (redtmwf_refl hn')).
    - apply convtm_convneu; [constructor|exact hc].
    - constructor; assumption.
  Qed.

  Lemma SumRedTmEq_reflect {Γ A B} (SA : SumRedTy Γ A B) RL RR :
    Reflects Γ A (SumRedTmEq SA RL RR).
  Proof.
    intros n n' _ _ tyn tyn' h.
    pose proof (red_whnf_conv (SumRedTy_redL _ _ _ SA) (SumRedTy_eq _ _ _ SA))
      as hA.
    pose proof (ty_conv tyn hA) as hn; pose proof (ty_conv tyn' hA) as hn'.
    pose proof (convneu_conv h hA) as hc.
    econstructor; [exact (redtmwf_refl hn)|exact (redtmwf_refl hn')| |].
    - apply convtm_convneu; [constructor|exact hc].
    - constructor; assumption.
  Qed.

End NeutralCasesUnitBoolSum.
