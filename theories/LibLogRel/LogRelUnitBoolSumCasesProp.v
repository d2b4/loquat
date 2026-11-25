(** The cases of the unit type, booleans and binary sums in the laws of
    the logical relations of D5 and D5-Ind, generic over the terms:
    weakening, the data of each case and its term relation at a
    weakening; and symmetry, the data with its two sides swapped and the
    term relation flipped, transported to the swapped data.

    Source: Written here, in the forms of LibLogRel's
    LogRelWeakeningCasesProp and LogRelSymmetryCasesProp, which follow LogRel-Coq (Adjedj,
    Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à la Coq,
    CPP 2024) at commit 9ca549d: unit as the empty type, booleans as the
    natural numbers, and sums as identity types, whose summands'
    relations are flipped as the carrier's is. Moved here from D5's
    LogicalRelation/WeakeningCasesUnitBoolSum.v and
    SymmetryCasesUnitBoolSum.v, with the
    terms made a parameter and the formers' renaming laws those of
    Syntax/SumLaws.v (docs/plans/d5-families.md, part (i7e1)).

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import JudgmentNotations SumFormers
  GenericProperties TypingBaseProperties ConvTypeBaseProperties
  ConvTermBaseProperties ConvNeuBaseProperties RedTypeProperties
  RedTermBaseProperties SigIdGenericConsequences LogRelUnitBoolSumProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import WellWeakening SumLaws.
From Stdlib Require Import CRelationClasses.

Section UnitBoolSumCases.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {whne : term -> Type} {red : term -> term -> Set}
    `{Unit : HasUnit term} `{Tt : HasTt term} `{Bool : HasBool term}
    `{BTrue : HasTrue term} `{BFalse : HasFalse term}
    `{BoolElim : HasBoolElim term} `{Sum : HasSum term} `{Inl : HasInl term}
    `{Inr : HasInr term} `{SumElim : HasSumElim term}
    {SuLaws : SumLaws (Unit := Unit) (Tt := Tt) (Bool := Bool) (BTrue := BTrue)
      (BFalse := BFalse) (BoolElim := BoolElim) (Sum := Sum) (Inl := Inl)
      (Inr := Inr) (SumElim := SumElim)}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}
    `{!WfContextProperties (term := term) (ta := ta)}
    `{!WfTypeBaseProperties (term := term) (ta := ta)}
    `{!TypingBaseProperties (term := term) (ta := ta)}
    `{!ConvTypeBaseProperties (term := term) (ta := ta)}
    `{!ConvTermBaseProperties (term := term) (ta := ta)}
    `{!ConvNeuBaseProperties (term := term) (whne := whne) (ta := ta)}
    `{!RedTypeProperties (term := term) (red := red) (ta := ta)}
    `{!RedTermBaseProperties (term := term) (red := red) (ta := ta)}.

  Local Notation UnitRedTy := (UnitRedTy (Unit := Unit)).
  Local Notation isLRUnit := (isLRUnit (Unit := Unit) (Tt := Tt)).
  Local Notation UnitRedTmEq := (UnitRedTmEq (Unit := Unit) (Tt := Tt)).
  Local Notation BoolRedTy := (BoolRedTy (Bool := Bool)).
  Local Notation BoolPropEq := (BoolPropEq (Bool := Bool) (BTrue := BTrue) (BFalse := BFalse)).
  Local Notation BoolRedTmEq := (BoolRedTmEq (Bool := Bool) (BTrue := BTrue) (BFalse := BFalse)).
  Local Notation SumRedTy := (SumRedTy (Sum := Sum)).
  Local Notation SumPropEq := (SumPropEq (Sum := Sum) (Inl := Inl) (Inr := Inr)).
  Local Notation SumRedTmEq := (SumRedTmEq (Sum := Sum) (Inl := Inl) (Inr := Inr)).

  (** The conversions' symmetry and transitivity, at a type that
      instance search does not see through, such as [Bool], whose type
      is a class. *)
  Let convtm_sym {Γ A t u} : [Γ |- t ≅ u : A] -> [Γ |- u ≅ t : A].
  Proof. intros h; symmetry; exact h. Qed.
  Let convneu_sym {Γ A t u} : [Γ |- t ~ u : A] -> [Γ |- u ~ t : A].
  Proof. intros h; symmetry; exact h. Qed.

  (** The formers' renaming laws, at this section's formers. *)
  Local Notation wk_unit := (wk_unit (SuLaws := SuLaws)).
  Local Notation wk_bool := (wk_bool (SuLaws := SuLaws)).
  Local Notation wk_true := (wk_true (SuLaws := SuLaws)).
  Local Notation wk_false := (wk_false (SuLaws := SuLaws)).
  Local Notation wk_sum := (wk_sum (SuLaws := SuLaws)).
  Local Notation wk_inl := (wk_inl (SuLaws := SuLaws)).
  Local Notation wk_inr := (wk_inr (SuLaws := SuLaws)).
  Local Notation Tt_ren := (Tt_ren (SumLaws := SuLaws)).

  (** ** Weakening *)

  Section Weakening.
    Variables (Γ Δ : list term) (ρ : Δ ≤ Γ) (wfΔ : [|- Δ]).

    (** [h], a judgment at a weakening, with the formers pushed past
        it. *)
    Local Ltac wk_exact h :=
      let h' := fresh "h" in pose proof h as h';
      rewrite ?(wk_unit ρ), ?(wk_bool ρ), ?(wk_true ρ), ?(wk_false ρ),
        ?(wk_sum ρ), ?(wk_inl ρ), ?(wk_inr ρ) in h';
      exact h'.

    Definition UnitRedTy_wk {A B} (h : UnitRedTy Γ A B) :
      UnitRedTy Δ A⟨ρ⟩ B⟨ρ⟩.
    Proof.
      destruct h as [hL hR]; constructor;
        [wk_exact (redtywf_wk ρ wfΔ hL)|wk_exact (redtywf_wk ρ wfΔ hR)].
    Defined. (* data: a witness in Type *)

    Lemma isLRUnit_wk {n} : isLRUnit Γ n -> isLRUnit Δ n⟨ρ⟩.
    Proof.
      intros [|n' tyn hn].
      - assert (e : (Tt : term)⟨ρ⟩ = (Tt : term)) by exact (Tt_ren _).
        rewrite e; constructor.
      - constructor; [wk_exact (ty_wk ρ wfΔ tyn)|wk_exact (convneu_wk ρ wfΔ hn)].
    Qed.

    Lemma UnitRedTmEq_wk {t u} :
      UnitRedTmEq Γ t u -> UnitRedTmEq Δ t⟨ρ⟩ u⟨ρ⟩.
    Proof.
      intros [nfL nfR redL redR unitL unitR].
      apply (Build_UnitRedTmEq _ _ _ nfL⟨ρ⟩ nfR⟨ρ⟩).
      - wk_exact (redtmwf_wk ρ wfΔ redL).
      - wk_exact (redtmwf_wk ρ wfΔ redR).
      - exact (isLRUnit_wk unitL).
      - exact (isLRUnit_wk unitR).
    Qed.

    Definition BoolRedTy_wk {A B} (h : BoolRedTy Γ A B) :
      BoolRedTy Δ A⟨ρ⟩ B⟨ρ⟩.
    Proof.
      destruct h as [hL hR]; constructor;
        [wk_exact (redtywf_wk ρ wfΔ hL)|wk_exact (redtywf_wk ρ wfΔ hR)].
    Defined. (* data: a witness in Type *)

    Lemma BoolRedTmEq_wk {t u} :
      BoolRedTmEq Γ t u -> BoolRedTmEq Δ t⟨ρ⟩ u⟨ρ⟩.
    Proof.
      intros [nfL nfR redL redR eq prop].
      apply (Build_BoolRedTmEq _ _ _ nfL⟨ρ⟩ nfR⟨ρ⟩).
      - wk_exact (redtmwf_wk ρ wfΔ redL).
      - wk_exact (redtmwf_wk ρ wfΔ redR).
      - wk_exact (convtm_wk ρ wfΔ eq).
      - destruct prop as [| |n n' tyn tyn' hn];
          rewrite ?(wk_true ρ), ?(wk_false ρ); constructor;
          [wk_exact (ty_wk ρ wfΔ tyn)|wk_exact (ty_wk ρ wfΔ tyn')
          |wk_exact (convneu_wk ρ wfΔ hn)].
    Qed.

    Definition SumRedTy_wk {A B} (SA : SumRedTy Γ A B) : SumRedTy Δ A⟨ρ⟩ B⟨ρ⟩.
    Proof.
      refine {| SumRedTy_lhsL := (SumRedTy_lhsL SA)⟨ρ⟩ ;
        SumRedTy_lhsR := (SumRedTy_lhsR SA)⟨ρ⟩ ;
        SumRedTy_rhsL := (SumRedTy_rhsL SA)⟨ρ⟩ ;
        SumRedTy_rhsR := (SumRedTy_rhsR SA)⟨ρ⟩ |}.
      - wk_exact (redtywf_wk ρ wfΔ (SumRedTy_redL _ _ _ SA)).
      - wk_exact (redtywf_wk ρ wfΔ (SumRedTy_redR _ _ _ SA)).
      - wk_exact (convty_wk ρ wfΔ (SumRedTy_eq _ _ _ SA)).
    Defined. (* data: a witness in Type; projections on it reduce *)

    Lemma SumRedTy_outTy_wk {A B} (SA : SumRedTy Γ A B) :
      SumRedTy_outTy (SumRedTy_wk SA) = (SumRedTy_outTy SA)⟨ρ⟩.
    Proof. unfold SumRedTy_outTy; cbn; symmetry; apply wk_sum. Qed.

    Lemma SumRedTmEq_wk {A B} (SA : SumRedTy Γ A B)
      (RL RL' RR RR' : term -> term -> Prop) :
      (forall a b, RL a b -> RL' a⟨ρ⟩ b⟨ρ⟩) ->
      (forall a b, RR a b -> RR' a⟨ρ⟩ b⟨ρ⟩) ->
      forall t u, SumRedTmEq SA RL RR t u ->
        SumRedTmEq (SumRedTy_wk SA) RL' RR' t⟨ρ⟩ u⟨ρ⟩.
    Proof.
      intros hRL hRR t u [nfL nfR redL redR eq prop].
      apply (Build_SumRedTmEq _ _ _ _ _ _ _ _ nfL⟨ρ⟩ nfR⟨ρ⟩);
        rewrite ?SumRedTy_outTy_wk.
      - exact (redtmwf_wk ρ wfΔ redL).
      - exact (redtmwf_wk ρ wfΔ redR).
      - exact (convtm_wk ρ wfΔ eq).
      - destruct prop as [A' A'' B' B'' a a' hA' hA'' hB' hB'' eA eA' eB eB' ha
          |A' A'' B' B'' b b' hA' hA'' hB' hB'' eA eA' eB eB' hb
          |n n' tyn tyn' hn].
        + rewrite !(wk_inl ρ); apply inlReq; cbn;
            [exact (wft_wk ρ wfΔ hA')|exact (wft_wk ρ wfΔ hA'')
            |exact (wft_wk ρ wfΔ hB')|exact (wft_wk ρ wfΔ hB'')
            |exact (convty_wk ρ wfΔ eA)|exact (convty_wk ρ wfΔ eA')
            |exact (convty_wk ρ wfΔ eB)|exact (convty_wk ρ wfΔ eB')
            |apply hRL; exact ha].
        + rewrite !(wk_inr ρ); apply inrReq; cbn;
            [exact (wft_wk ρ wfΔ hA')|exact (wft_wk ρ wfΔ hA'')
            |exact (wft_wk ρ wfΔ hB')|exact (wft_wk ρ wfΔ hB'')
            |exact (convty_wk ρ wfΔ eA)|exact (convty_wk ρ wfΔ eA')
            |exact (convty_wk ρ wfΔ eB)|exact (convty_wk ρ wfΔ eB')
            |apply hRR; exact hb].
        + apply sumNeReq; rewrite SumRedTy_outTy_wk;
            [exact (ty_wk ρ wfΔ tyn)|exact (ty_wk ρ wfΔ tyn')
            |exact (convneu_wk ρ wfΔ hn)].
    Qed.

  End Weakening.

  (** ** Symmetry *)

  Definition UnitRedTy_sym {Γ A B} (h : UnitRedTy Γ A B) : UnitRedTy Γ B A :=
    {| UnitRedTy_redL := UnitRedTy_redR _ _ _ h ;
       UnitRedTy_redR := UnitRedTy_redL _ _ _ h |}.

  Lemma UnitRedTmEq_sym {Γ t u} : UnitRedTmEq Γ t u -> UnitRedTmEq Γ u t.
  Proof.
    intros [nfL nfR redt redu ht hu].
    exact (Build_UnitRedTmEq Γ u t nfR nfL redu redt hu ht).
  Qed.

  Definition BoolRedTy_sym {Γ A B} (h : BoolRedTy Γ A B) : BoolRedTy Γ B A :=
    {| BoolRedTy_redL := BoolRedTy_redR _ _ _ h ;
       BoolRedTy_redR := BoolRedTy_redL _ _ _ h |}.

  Lemma BoolRedTmEq_sym {Γ t u} : BoolRedTmEq Γ t u -> BoolRedTmEq Γ u t.
  Proof.
    intros [nfL nfR redt redu htu hp].
    apply Build_BoolRedTmEq with (nfL := nfR) (nfR := nfL);
      [exact redu|exact redt|exact (convtm_sym htu)|].
    destruct hp as [| |n n' hn hn' hnn'];
      [constructor|constructor|constructor 3];
      [exact hn'|exact hn|exact (convneu_sym hnn')].
  Qed.

  Definition SumRedTy_sym {Γ A B} (h : SumRedTy Γ A B) : SumRedTy Γ B A :=
    {| SumRedTy_lhsL := SumRedTy_lhsR h ; SumRedTy_lhsR := SumRedTy_lhsL h ;
       SumRedTy_rhsL := SumRedTy_rhsR h ; SumRedTy_rhsR := SumRedTy_rhsL h ;
       SumRedTy_redL := SumRedTy_redR _ _ _ h ;
       SumRedTy_redR := SumRedTy_redL _ _ _ h ;
       SumRedTy_eq := symmetry (SumRedTy_eq _ _ _ h) |}.

  Section SumSym.
    Context {Γ A B} (SA : SumRedTy Γ A B) (RL RR : term -> term -> Prop)
      (hlhs : [Γ |- SumRedTy_lhsL SA ≅ SumRedTy_lhsR SA])
      (hrhs : [Γ |- SumRedTy_rhsL SA ≅ SumRedTy_rhsR SA]).

    (** The injections' summands, convertible to the sum's on the left,
        are so to the sum's on the right. *)
    Lemma SumPropEq_sym {t u} :
      SumPropEq SA RL RR u t ->
      SumPropEq (SumRedTy_sym SA) (fun a b => RL b a) (fun a b => RR b a) t u.
    Proof.
      intros [?????? hA' hA'' hB' hB'' hc hc' hd hd' hab
        |?????? hA' hA'' hB' hB'' hc hc' hd hd' hab|n n' hn hn' hnn'].
      all: [> apply inlReq|apply inrReq|apply sumNeReq]; cbn;
        try assumption.
      all: try solve [etransitivity;
        [symmetry; first [exact hlhs|exact hrhs]|eassumption]].
      1,2: eapply ty_conv; [eassumption|apply SumRedTy_eq].
      eapply convneu_conv; [symmetry; exact hnn'|apply SumRedTy_eq].
    Qed.

    Lemma SumRedTmEq_sym {t u} :
      SumRedTmEq SA RL RR u t ->
      SumRedTmEq (SumRedTy_sym SA) (fun a b => RL b a) (fun a b => RR b a) t u.
    Proof.
      intros [nfL nfR redu redt htu hp].
      apply Build_SumRedTmEq with (nfL := nfR) (nfR := nfL); cbn.
      1,2: eapply redtmwf_conv; [eassumption|apply SumRedTy_eq].
      - eapply convtm_conv; [symmetry; exact htu|apply SumRedTy_eq].
      - apply SumPropEq_sym; exact hp.
    Qed.

  End SumSym.

End UnitBoolSumCases.
