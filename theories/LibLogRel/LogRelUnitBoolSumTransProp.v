(** The cases of the unit type, booleans and binary sums in the
    transitivity of the logical relations of D5 and D5-Ind, generic over
    the terms: the data of two sums composed, and the term relations of
    each case composed. The facts of the terms they use are hypotheses:
    the booleans' values and the injections are weak-head normal forms
    and not neutrals.

    Source: Written here, in the form of LibLogRel's
    LogRelTransitivityCasesProp, which follows LogRel-Coq (Adjedj,
    Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à la Coq,
    CPP 2024) at commit 9ca549d: unit as the empty type, booleans as the
    natural numbers, and sums as identity types, whose summands'
    relations compose by the transitivity that the induction gives at
    the summands, where identity types use the carrier's partial
    equivalence. Moved here from D5's
    LogicalRelation/TransitivityCasesUnitBoolSum.v, with the terms made
    a parameter (docs/plans/d5-families.md, part (i7e1)).

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import JudgmentNotations SumFormers
  TypingBaseProperties ConvTypeBaseProperties ConvTermBaseProperties
  ConvNeuBaseProperties RedTermBaseProperties GenericDeterminism
  LogRelTransitivityParamProp LogRelUnitBoolSumProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.

Section UnitBoolSumTrans.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {isType whne : term -> Type} {red : term -> term -> Set}
    (* in Set, as in LibLogRel's LogRelTransitivityCasesProp *)
    {whnf : term -> Set}
    `{Unit : HasUnit term} `{Tt : HasTt term} `{Bool : HasBool term}
    `{BTrue : HasTrue term} `{BFalse : HasFalse term}
    `{Sum : HasSum term} `{Inl : HasInl term} `{Inr : HasInr term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}
    `{!TypingBaseProperties (term := term) (ta := ta)}
    `{!ConvTypeBaseProperties (term := term) (ta := ta)}
    `{!ConvTermBaseProperties (term := term) (ta := ta)}
    `{!ConvNeuBaseProperties (term := term) (whne := whne) (ta := ta)}
    `{!RedTermBaseProperties (term := term) (red := red) (ta := ta)}
    `{!WhRedLaws isType whnf whne red}.

  Local Notation UnitRedTmEq := (UnitRedTmEq (Unit := Unit) (Tt := Tt)).
  Local Notation BoolPropEq := (BoolPropEq (Bool := Bool) (BTrue := BTrue) (BFalse := BFalse)).
  Local Notation BoolRedTmEq := (BoolRedTmEq (Bool := Bool) (BTrue := BTrue) (BFalse := BFalse)).
  Local Notation SumRedTy := (SumRedTy (Sum := Sum)).
  Local Notation SumPropEq := (SumPropEq (Sum := Sum) (Inl := Inl) (Inr := Inr)).
  Local Notation SumRedTmEq := (SumRedTmEq (Sum := Sum) (Inl := Inl) (Inr := Inr)).

  (** The booleans' values and the injections are weak-head normal and
      not neutral. *)
  Hypothesis whnf_True : whnf BTrue.
  Hypothesis whnf_False : whnf BFalse.
  Hypothesis whnf_Inl : forall A B a, whnf (Inl A B a).
  Hypothesis whnf_Inr : forall A B b, whnf (Inr A B b).
  Hypothesis whne_True : whne BTrue -> False.
  Hypothesis whne_False : whne BFalse -> False.
  Hypothesis whne_Inl : forall A B a, whne (Inl A B a) -> False.
  Hypothesis whne_Inr : forall A B b, whne (Inr A B b) -> False.

  (** The injections are injective and distinct. *)
  Hypothesis Inl_inj : forall A A' B B' a a',
    @eq term (Inl A B a) (Inl A' B' a') -> A = A' /\ B = B' /\ a = a'.
  Hypothesis Inr_inj : forall A A' B B' b b',
    @eq term (Inr A B b) (Inr A' B' b') -> A = A' /\ B = B' /\ b = b'.
  Hypothesis Inl_Inr : forall A A' B B' a b,
    @eq term (Inl A B a) (Inr A' B' b) -> False.

  (** The conversions' symmetry and transitivity, at a type that
      instance search does not see through, such as [Bool], whose type
      is a class. *)
  Let convtm_trans {Γ A t u v} :
    [Γ |- t ≅ u : A] -> [Γ |- u ≅ v : A] -> [Γ |- t ≅ v : A].
  Proof. intros h h'; etransitivity; [exact h|exact h']. Qed.
  Let convneu_sym {Γ A t u} : [Γ |- t ~ u : A] -> [Γ |- u ~ t : A].
  Proof. intros h; symmetry; exact h. Qed.
  Let convneu_trans {Γ A t u v} :
    [Γ |- t ~ u : A] -> [Γ |- u ~ v : A] -> [Γ |- t ~ v : A].
  Proof. intros h h'; etransitivity; [exact h|exact h']. Qed.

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
    intros [| |?? ?? hnn']; split; constructor;
      try solve [exact whnf_True|exact whnf_False].
    all: apply whnf_of_whne; first [exact (convneu_whne hnn')
      |exact (convneu_whne (convneu_sym hnn'))].
  Qed.

  Lemma BoolRedTmEq_trans {Γ t u v} :
    BoolRedTmEq Γ t u -> BoolRedTmEq Γ u v -> BoolRedTmEq Γ t v.
  Proof.
    intros [nfL nfR rt ru htu hp] [nfL' nfR' ru' rv huv hp'].
    assert (e : nfR = nfL').
    { destruct (BoolPropEq_whnf hp) as [_ [w]].
      destruct (BoolPropEq_whnf hp') as [[w'] _].
      eapply redtmwf_whnf_det; eassumption. }
    subst; apply Build_BoolRedTmEq with (nfL := nfL) (nfR := nfR');
      [exact rt|exact rv|exact (convtm_trans htu huv)|].
    destruct hp as [| |n n' hn hn' hnn'].
    1,2: inversion hp' as [| |? ? hn2 hv' hnv]; subst;
      try solve [constructor];
      exfalso; pose proof (convneu_whne hnv) as w;
      first [exact (whne_True w)|exact (whne_False w)].
    pose proof (convneu_whne (convneu_sym hnn')) as w.
    inversion hp' as [| |? ? hn2 hv' hnv]; subst;
      try solve [destruct (whne_True w)|destruct (whne_False w)].
    apply boolNeReq; [exact hn|exact hv'|exact (convneu_trans hnn' hnv)].
  Qed.

  (** ** Binary sums *)

  Definition SumRedTy_trans {Γ A B C} (SA : SumRedTy Γ A B)
    (SB : SumRedTy Γ B C)
    (e : SumRedTy_outTy SB = Sum (SumRedTy_lhsR SA) (SumRedTy_rhsR SA)) :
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
    intros [| |?? ?? hnn']; split; constructor;
      try solve [apply whnf_Inl|apply whnf_Inr].
    all: apply whnf_of_whne; first [exact (convneu_whne hnn')
      |exact (convneu_whne (convneu_sym hnn'))].
  Qed.

  Section Sum.
    Context {Γ A B C} (SA : SumRedTy Γ A B) (SB : SumRedTy Γ B C)
      (e : SumRedTy_outTy SB = Sum (SumRedTy_lhsR SA) (SumRedTy_rhsR SA))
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
      1: remember (Inl A'' B'' a') as w eqn:ew.
      2: remember (Inr A'' B'' a') as w eqn:ew.
      3: remember n' as w eqn:ew.
      all: destruct hp' as
          [A2 A3 B2 B3 a2 a3 hA2 hA3 hB2 hB3 hc2 hc3 hd2 hd3 hab2
          |A2 A3 B2 B3 a2 a3 hA2 hA3 hB2 hB3 hc2 hc3 hd2 hd3 hab2
          |n2 n3 hn2 hn3 hnn3].
      (* The cases in order: the left pair's first part an [Inl], an
         [Inr] or a neutral, against the right pair's. *)
      - apply Inl_inj in ew as (-> & -> & ->); apply inlReq; cbn; try assumption.
        + etransitivity; [exact hc'|etransitivity; [symmetry; exact hc2|exact hc3]].
        + etransitivity; [exact hd'|etransitivity; [symmetry; exact hd2|exact hd3]].
        + exact (htrL _ _ _ hab hab2).
      - exfalso; exact (Inl_Inr _ _ _ _ _ _ (eq_sym ew)).
      - exfalso; subst; exact (whne_Inl _ _ _ (convneu_whne hnn3)).
      - exfalso; exact (Inl_Inr _ _ _ _ _ _ ew).
      - apply Inr_inj in ew as (-> & -> & ->); apply inrReq; cbn; try assumption.
        + etransitivity; [exact hc'|etransitivity; [symmetry; exact hc2|exact hc3]].
        + etransitivity; [exact hd'|etransitivity; [symmetry; exact hd2|exact hd3]].
        + exact (htrR _ _ _ hab hab2).
      - exfalso; subst; exact (whne_Inr _ _ _ (convneu_whne hnn3)).
      - exfalso; subst; exact (whne_Inl _ _ _ (convneu_whne (convneu_sym hnn'))).
      - exfalso; subst; exact (whne_Inr _ _ _ (convneu_whne (convneu_sym hnn'))).
      - subst; apply sumNeReq; cbn; [exact hn|eapply ty_conv; eassumption|].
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
        eapply redtmwf_whnf_det; eassumption. }
      subst; apply Build_SumRedTmEq with (nfL := nfL) (nfR := nfR'); cbn.
      - exact rt.
      - eapply redtmwf_conv; eassumption.
      - etransitivity; [exact htu|eapply convtm_conv; eassumption].
      - eapply SumPropEq_trans; eassumption.
    Qed.

  End Sum.

End UnitBoolSumTrans.
