(** The reflection of neutrals into the logical relations of D5 and
    D5-Ind at the unit type, booleans and binary sums, generic over the
    terms: convertible neutrals of such a type are related by its term
    relation. That booleans and sums are positive types is a hypothesis.

    Source: Written here, in the form of LibLogRel's
    LogRelNeutralCasesProp, which follows LogRel-Coq (Adjedj,
    Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à la Coq,
    CPP 2024) at commit 9ca549d: unit as the empty type, booleans as the
    natural numbers, and sums as identity types. Moved here from D5's
    LogicalRelation/NeutralCasesUnitBoolSum.v, with the terms made a
    parameter (docs/plans/d5-families.md, part (i7e1)).

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import TermFormers JudgmentNotations GenericJudgments SumFormers
  GenericProperties TypingBaseProperties ConvTypeBaseProperties
  ConvTermBaseProperties ConvNeuBaseProperties RedTypeProperties
  RedTermBaseProperties SigIdConvTermProperties SumTypingProperties
  LogRelNeutralParamProp LogRelNeutralCasesProp LogRelUnitBoolSumProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Stdlib Require Import CRelationClasses.

Section UnitBoolSumNeutral.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {whne isPosType : term -> Type} {red : term -> term -> Set}
    {isLift : term -> bool}
    `{Unit : HasUnit term} `{Tt : HasTt term} `{Bool : HasBool term}
    `{BTrue : HasTrue term} `{BFalse : HasFalse term}
    `{Sum : HasSum term} `{Inl : HasInl term} `{Inr : HasInr term}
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
    `{!RedTermBaseProperties (term := term) (red := red) (ta := ta)}
    `{Rel : HasRel term} `{Prod : HasProd term} `{Lam : HasLam term}
    `{App : HasApp term} `{Nat : HasNat term} `{Zero : HasZero term}
    `{Succ : HasSucc term} `{Empty : HasEmpty term} `{Sig : HasSig term}
    `{Pair : HasPair term} `{Fst : HasFst term} `{Snd : HasSnd term}
    `{Id : HasId term} `{Refl : HasRefl term}
    `{!ConvTypeSumProperties (term := term) (Unit := Unit) (Bool := Bool)
      (Sum := Sum) (ta := ta)}
    `{!ConvTermProperties (term := term) (isPosType := isPosType) (ta := ta)}.

  Local Notation UnitRedTmEq := (UnitRedTmEq (Unit := Unit) (Tt := Tt)).
  Local Notation BoolRedTmEq := (BoolRedTmEq (Bool := Bool) (BTrue := BTrue) (BFalse := BFalse)).
  Local Notation SumRedTy := (SumRedTy (Sum := Sum)).
  Local Notation SumRedTmEq := (SumRedTmEq (Sum := Sum) (Inl := Inl) (Inr := Inr)).

  (** The neutral conversion's symmetry and transitivity, at a type
      that instance search does not see through, such as [Unit], whose
      type is a class. *)
  Let convneu_sym {Γ A t u} : [Γ |- t ~ u : A] -> [Γ |- u ~ t : A].
  Proof. intros h; symmetry; exact h. Qed.
  Let convneu_trans {Γ A t u v} :
    [Γ |- t ~ u : A] -> [Γ |- u ~ v : A] -> [Γ |- t ~ v : A].
  Proof. intros h h'; etransitivity; [exact h|exact h']. Qed.

  (** The booleans and sums are positive. *)
  Hypothesis isPosType_Bool : isPosType Bool.
  Hypothesis isPosType_Sum : forall A B, isPosType (Sum A B).

  Local Notation Reflects := (Reflects isLift).

  (** A neutral of the unit type is related to every other: each is
      related to itself. *)
  Lemma UnitRedTmEq_reflect {Γ A} :
    [Γ |- A :⤳*: (Unit : term)] -> Reflects Γ A (UnitRedTmEq Γ).
  Proof.
    intros redA n n' _ _ tyn tyn' h.
    assert (hA : [Γ |- A ≅ (Unit : term)])
      by (eapply red_whnf_conv; [exact redA|];
        eapply convty_unit, wfc_wft, tyr_wf_l, redA).
    pose proof (ty_conv tyn hA) as hn; pose proof (ty_conv tyn' hA) as hn'.
    pose proof (convneu_conv h hA) as hc.
    apply (Build_UnitRedTmEq _ _ _ n n' (redtmwf_refl hn) (redtmwf_refl hn')).
    - constructor; [exact hn|exact (convneu_trans hc (convneu_sym hc))].
    - constructor; [exact hn'|exact (convneu_trans (convneu_sym hc) hc)].
  Qed.

  Lemma BoolRedTmEq_reflect {Γ A} :
    [Γ |- A :⤳*: (Bool : term)] -> Reflects Γ A (BoolRedTmEq Γ).
  Proof.
    intros redA n n' _ _ tyn tyn' h.
    assert (hA : [Γ |- A ≅ (Bool : term)])
      by (eapply red_whnf_conv; [exact redA|];
        eapply convty_bool, wfc_wft, tyr_wf_l, redA).
    pose proof (ty_conv tyn hA) as hn; pose proof (ty_conv tyn' hA) as hn'.
    pose proof (convneu_conv h hA) as hc.
    apply (Build_BoolRedTmEq _ _ _ n n' (redtmwf_refl hn) (redtmwf_refl hn')).
    - apply convtm_convneu; [exact isPosType_Bool|exact hc].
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
    - apply convtm_convneu; [apply isPosType_Sum|exact hc].
    - constructor; assumption.
  Qed.

End UnitBoolSumNeutral.
