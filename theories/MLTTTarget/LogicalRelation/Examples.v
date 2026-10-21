(** Tests of D5's logical relation: [U 0] reducible at level 1, the
    type of functions on the natural numbers, and the new cases, a sum
    of the booleans and the unit type and a left injection into it.

    Source: Written here. The first two examples are those of D3's
    MLTTUniverses.LogicalRelation.Examples, written for the experiment
    "Predicative hierarchy for D3's relation"; its example of the code
    of [U 0] needs the codes' lemmas of D3's relation, which D5 does
    not have yet.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.

Section Examples.
  Context `{GenericTypingProperties}.

  (** [U 0] is reducible at level 1, its terms related by the relation
      of [U 0]'s codes, whose decodings are related at level 0. *)
  Example red_U0 Γ : [|- Γ] -> [Γ ||-<1> U 0].
  Proof.
    intros hΓ; exists (URedTmEq (LogRel 0) 0 Γ).
    unshelve refine (LRU (Build_URedTy _ _ _ _ 0 _ _ _) _).
    1: constructor.
    3: apply RelEquiv_refl.
    all: eapply redtywf_refl, wft_U; tea.
  Qed.

  (** The type of functions on the natural numbers is reducible at level
      0, with the relation of the natural numbers for its domain and for
      every instance of its codomain. *)
  Example red_arr_nat Γ : [|- Γ] -> [Γ ||-<0> tProd tNat tNat].
  Proof.
    intros hΓ.
    assert [|- Γ ,, tNat] by (eapply wfc_cons; tea; eapply wft_nat; tea).
    eexists.
    unshelve eapply LRPi with
      (ΠA := Build_ParamRedTy _ _ _ _ tNat tNat tNat tNat _ _ _ _ _ _ _ _)
      (RA := fun Δ _ => NatRedTmEq Δ) (RB := fun Δ _ _ _ => NatRedTmEq Δ).
    all: cbn.
    11: apply RelEquiv_refl.
    1,2: eapply redtywf_refl, wft_prod; eapply wft_nat; tea.
    1-4: eapply wft_nat; tea.
    1: eapply convty_nat; tea.
    1: eapply convty_prod; [eapply wft_nat|eapply convty_nat|eapply convty_nat]; tea.
    all: intros; eapply LRNat;
      [econstructor; eapply redtywf_refl, wft_nat; tea | apply RelEquiv_refl].
  Qed.

  (** The sum of the booleans and the unit type, reducible at level 0
      with the relations of its summands. *)
  Definition sum_bool_unit Γ (hΓ : [|- Γ]) :
    SumRedTy Γ (tSum tBool tUnit) (tSum tBool tUnit) :=
    {| SumRedTy_lhsL := tBool ; SumRedTy_lhsR := tBool ;
       SumRedTy_rhsL := tUnit ; SumRedTy_rhsR := tUnit ;
       SumRedTy_redL := redtywf_refl (wft_sum (wft_bool hΓ) (wft_unit hΓ)) ;
       SumRedTy_redR := redtywf_refl (wft_sum (wft_bool hΓ) (wft_unit hΓ)) ;
       SumRedTy_eq := convty_sum (convty_bool hΓ) (convty_unit hΓ) |}.

  Lemma LR_sum_bool_unit Γ (hΓ : [|- Γ]) :
    LogRel 0 Γ (tSum tBool tUnit) (tSum tBool tUnit)
      (SumRedTmEq (sum_bool_unit Γ hΓ) (BoolRedTmEq Γ) (UnitRedTmEq Γ)).
  Proof.
    eapply LRSum; [| | apply RelEquiv_refl]; cbn.
    - eapply LRBool; [| apply RelEquiv_refl].
      constructor; eapply redtywf_refl, wft_bool; tea.
    - eapply LRUnit; [| apply RelEquiv_refl].
      constructor; eapply redtywf_refl, wft_unit; tea.
  Qed.

  Example red_sum_bool_unit Γ : [|- Γ] -> [Γ ||-<0> tSum tBool tUnit].
  Proof. intros hΓ; eexists; exact (LR_sum_bool_unit Γ hΓ). Qed.

  (** The left injection of [tTrue] is a reducible term of that sum,
      related to itself through the booleans' relation. *)
  Example red_inl_true Γ :
    [|- Γ] -> [Γ ||-<0> tInl tBool tUnit tTrue : tSum tBool tUnit].
  Proof.
    intros hΓ; eexists; split; [exact (LR_sum_bool_unit Γ hΓ) |].
    assert [Γ |- tBool] by (eapply wft_bool; tea).
    assert [Γ |- tUnit] by (eapply wft_unit; tea).
    assert [Γ |- tBool ≅ tBool] by (eapply convty_bool; tea).
    assert [Γ |- tUnit ≅ tUnit] by (eapply convty_unit; tea).
    assert [Γ |- tTrue : tBool] by (eapply ty_true; tea).
    eapply Build_SumRedTmEq with
      (nfL := tInl tBool tUnit tTrue) (nfR := tInl tBool tUnit tTrue); cbn.
    1,2: eapply redtmwf_refl, ty_inl; tea.
    1: eapply convtm_inl; tea; eapply convtm_true; tea.
    eapply inlReq; tea.
    econstructor; [eapply redtmwf_refl; tea .. | | constructor].
    eapply convtm_true; tea.
  Qed.

End Examples.
