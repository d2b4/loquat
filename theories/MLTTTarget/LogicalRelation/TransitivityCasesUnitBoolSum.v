(** The cases of the transitivity of D5's logical relation for the unit
    type, booleans and binary sums: the data of two such types composed,
    and their term relations composed.

    Source: Written here, in the form of D5's
    MLTTTarget.LogicalRelation.TransitivityCases (after LogRel-Coq at
    commit 9ca549d): unit as the empty type, booleans as the natural
    numbers, and sums as identity types, whose summands' relations
    compose by the transitivity that the induction gives at the
    summands, where identity types use the carrier's partial
    equivalence.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def, Stdlib.

    License: MIT. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.

Section TransitivityCasesUnitBoolSum.
  Context `{GenericTypingProperties}.

  (** ** The unit type *)

  Lemma UnitRedTmEq_trans {Γ t u v} :
    UnitRedTmEq Γ t u -> UnitRedTmEq Γ u v -> UnitRedTmEq Γ t v.
  Proof.
    intros [nfL nfR rt ru ht hu] [nfL' nfR' ru' rv hu' hv].
    exact (Build_UnitRedTmEq Γ t v nfL nfR' rt rv ht hv).
  Qed.

  (** ** Booleans *)

  Lemma BoolPropEq_whnf {Γ n n'} :
    BoolPropEq Γ n n' -> inhabited (whnf n) /\ inhabited (whnf n').
  Proof.
    intros [| |?? ?? hnn']; split; constructor; try solve [constructor].
    all: apply whnf_whne; first [exact (convneu_whne hnn')
      |exact (convneu_whne (symmetry hnn'))].
  Qed.

  Lemma BoolRedTmEq_trans {Γ t u v} :
    BoolRedTmEq Γ t u -> BoolRedTmEq Γ u v -> BoolRedTmEq Γ t v.
  Proof.
    intros [nfL nfR rt ru htu hp] [nfL' nfR' ru' rv huv hp'].
    assert (e : nfR = nfL').
    { destruct (BoolPropEq_whnf hp) as [_ [w]].
      destruct (BoolPropEq_whnf hp') as [[w'] _].
      eapply redtmwf_det; eassumption. }
    subst; apply Build_BoolRedTmEq with (nfL := nfL) (nfR := nfR');
      [exact rt|exact rv|etransitivity; eassumption|].
    destruct hp as [| |n n' hn hn' hnn'].
    1,2: inversion hp' as [| |? ? hn2 hv' hnv]; subst;
      try solve [constructor];
      exfalso; pose proof (convneu_whne hnv) as w; inversion w.
    pose proof (convneu_whne (symmetry hnn')) as w.
    inversion hp' as [| |? ? hn2 hv' hnv]; subst; try solve [inversion w].
    apply boolNeReq; [exact hn|exact hv'|etransitivity; eassumption].
  Qed.

  (** ** Binary sums *)

  Definition SumRedTy_trans {Γ A B C} (SA : SumRedTy Γ A B)
    (SB : SumRedTy Γ B C)
    (e : SumRedTy_outTy SB = tSum (SumRedTy_lhsR SA) (SumRedTy_rhsR SA)) :
    SumRedTy Γ A C.
  Proof.
    refine {| SumRedTy_lhsL := SumRedTy_lhsL SA ;
      SumRedTy_lhsR := SumRedTy_lhsR SB ;
      SumRedTy_rhsL := SumRedTy_rhsL SA ;
      SumRedTy_rhsR := SumRedTy_rhsR SB ;
      SumRedTy_redL := SumRedTy_redL _ _ _ SA ;
      SumRedTy_redR := SumRedTy_redR _ _ _ SB ; SumRedTy_eq := _ |}.
    etransitivity; [apply SumRedTy_eq|].
    unfold SumRedTy_outTy in e; rewrite <- e; apply SumRedTy_eq.
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Lemma SumPropEq_whnf {Γ A B} {SA : SumRedTy Γ A B} {RL RR n n'} :
    SumPropEq SA RL RR n n' -> inhabited (whnf n) /\ inhabited (whnf n').
  Proof.
    intros [| |?? ?? hnn']; split; constructor; try solve [constructor].
    all: apply whnf_whne; first [exact (convneu_whne hnn')
      |exact (convneu_whne (symmetry hnn'))].
  Qed.

  Section Sum.
    Context {Γ A B C} (SA : SumRedTy Γ A B) (SB : SumRedTy Γ B C)
      (e : SumRedTy_outTy SB = tSum (SumRedTy_lhsR SA) (SumRedTy_rhsR SA))
      (RL RR RL' RR' : term -> term -> Prop)
      (htrL : forall a b c, RL a b -> RL' b c -> RL a c)
      (htrR : forall a b c, RR a b -> RR' b c -> RR a c).

    Lemma SumRedTy_outTy_conv : [Γ |- SumRedTy_outTy SB ≅ SumRedTy_outTy SA].
    Proof. rewrite e; symmetry; apply SumRedTy_eq. Qed.

    (** The summands of the middle injection link the two sides'. *)
    Lemma SumPropEq_trans {t u v} :
      SumPropEq SA RL RR t u -> SumPropEq SB RL' RR' u v ->
      SumPropEq (SumRedTy_trans SA SB e) RL RR t v.
    Proof.
      pose proof SumRedTy_outTy_conv as hconv.
      intros hp hp'.
      destruct hp as [A' A'' B' B'' a a' hA' hA'' hB' hB'' hc hc' hd hd' hab
        |A' A'' B' B'' a a' hA' hA'' hB' hB'' hc hc' hd hd' hab
        |n n' hn hn' hnn'].
      1,2: inversion hp' as
          [A2 A3 B2 B3 a2 a3 hA2 hA3 hB2 hB3 hc2 hc3 hd2 hd3 hab2
          |A2 A3 B2 B3 a2 a3 hA2 hA3 hB2 hB3 hc2 hc3 hd2 hd3 hab2
          |n2 n3 hn2 hn3 hnn3]; subst;
        try solve [exfalso; pose proof (convneu_whne hnn3) as w; inversion w].
      all: [> apply inlReq|apply inrReq|]; cbn; try assumption.
      all: try solve [first [exact (htrL _ _ _ hab hab2)
        |exact (htrR _ _ _ hab hab2)
        |etransitivity;
          [exact hc'|etransitivity; [symmetry; exact hc2|exact hc3]]
        |etransitivity;
          [exact hd'|etransitivity; [symmetry; exact hd2|exact hd3]]]].
      pose proof (convneu_whne (symmetry hnn')) as w.
      inversion hp' as [| |n2 n3 hn2 hn3 hnn3]; subst; try solve [inversion w].
      apply sumNeReq; cbn; [exact hn|eapply ty_conv; eassumption|].
      etransitivity; [exact hnn'|eapply convneu_conv; eassumption].
    Qed.

    Lemma SumRedTmEq_trans {t u v} :
      SumRedTmEq SA RL RR t u -> SumRedTmEq SB RL' RR' u v ->
      SumRedTmEq (SumRedTy_trans SA SB e) RL RR t v.
    Proof.
      intros [nfL nfR rt ru htu hp] [nfL' nfR' ru' rv huv hp'].
      pose proof SumRedTy_outTy_conv as hconv.
      assert (e' : nfR = nfL').
      { destruct (SumPropEq_whnf hp) as [_ [w]].
        destruct (SumPropEq_whnf hp') as [[w'] _].
        eapply redtmwf_det; eassumption. }
      subst; apply Build_SumRedTmEq with (nfL := nfL) (nfR := nfR'); cbn.
      - exact rt.
      - eapply redtmwf_conv; eassumption.
      - etransitivity; [exact htu|eapply convtm_conv; eassumption].
      - eapply SumPropEq_trans; eassumption.
    Qed.

  End Sum.

End TransitivityCasesUnitBoolSum.
