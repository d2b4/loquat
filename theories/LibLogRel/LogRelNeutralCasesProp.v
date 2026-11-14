(** Reflection of neutrals at the cases of the Prop-valued logical
    relations of D3 and D5 whose term relations have no families:
    neutral types, natural numbers, the empty type and identity types,
    generic over the terms. Convertible neutrals of such a type are
    related by its term relation, since the type is convertible to the
    weak-head normal form it reduces to ([red_whnf_conv]). The rows
    supply the conversion of the natural numbers and of the empty type
    with themselves, and that the natural numbers and identity types are
    positive types, as hypotheses.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Neutral.v at commit 9ca549d: reflect_ne,
    reflect_Nat, reflect_Empty and reflect_Id. Moved here from the
    copies of D3's LogicalRelation/NeutralCases.v in MLTTUniverses and
    MLTTTarget, with the terms made a parameter.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import TermFormers JudgmentNotations GenericJudgments
  GenericProperties TypingBaseProperties ConvTypeBaseProperties ConvTermBaseProperties
  ConvNeuBaseProperties RedTypeProperties RedTermBaseProperties SigIdConvTermProperties
  SigIdGenericConsequences LogRelNatProp LogRelEmptyProp LogRelIdProp LogRelNeutralProp
  LogRelNeutralParamProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.

Section NeutralCasesProp.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {isPosType whne : term -> Type}
    {El : term -> term} {isLift : term -> bool} {Univ : nat -> term}
    {red : term -> term -> Set}
    `{Rel : HasRel term} `{Prod : HasProd term} `{Lam : HasLam term} `{App : HasApp term}
    `{Nat : HasNat term} `{Zero : HasZero term} `{Succ : HasSucc term}
    `{Empty : HasEmpty term}
    `{Sig : HasSig term} `{Pair : HasPair term} `{Fst : HasFst term}
    `{Snd : HasSnd term} `{Id : HasId term} `{Refl : HasRefl term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}
    `{!WfContextProperties (term := term) (ta := ta)}
    `{!TypingBaseProperties (term := term) (ta := ta)}
    `{!ConvTypeBaseProperties (term := term) (ta := ta)}
    `{!ConvTermBaseProperties (term := term) (ta := ta)}
    `{!ConvNeuBaseProperties (term := term) (whne := whne) (ta := ta)}
    `{!RedTypeProperties (term := term) (red := red) (ta := ta)}
    `{!RedTermBaseProperties (term := term) (red := red) (ta := ta)}
    `{!ConvTermProperties (term := term) (isPosType := isPosType) (ta := ta)}.

  (** The natural numbers and identity types are positive, and the
      natural numbers and the empty type are convertible to themselves
      in every well-formed context. *)
  Hypothesis isPosType_Nat : isPosType Nat.
  Hypothesis isPosType_Id : forall A x y, isPosType (Id A x y).
  Hypothesis convty_Nat : forall Γ : list term, [|- Γ] -> [Γ |- Nat ≅ Nat].
  Hypothesis convty_Empty : forall Γ : list term, [|- Γ] -> [Γ |- Empty ≅ Empty].

  Local Notation Reflects := (Reflects isLift).

  (** A type is convertible to the weak-head normal form it reduces to,
      when that form is convertible to some type. *)
  Lemma red_whnf_conv {Γ : list term} {A X Y : term} :
    [Γ |- A :⤳*: X] -> [Γ |- X ≅ Y] -> [Γ |- A ≅ X].
  Proof.
    intros hA hXY; eapply convty_wfexp; [exact hA|apply redtywf_refl|].
    - exact (tyr_wf_r hA).
    - etransitivity; [exact hXY|symmetry; exact hXY].
  Qed.

  Lemma neRedTmEq_reflect {Γ : list term} {A B : term} (neA : neRedTy (term := term) (El := El) (isLift := isLift) (U := Univ) Γ A B) :
    Reflects Γ A (neRedTmEq Γ (neRedTy_ty neA)).
  Proof.
    intros n n' _ _ tyn tyn' h.
    pose proof (red_whnf_conv (neRedTy_redL _ _ _ neA) (neRedTy_eq _ _ _ neA))
      as hA.
    apply (Build_neRedTmEq _ _ _ _ n n').
    - exact (redtmwf_refl (ty_conv tyn hA)).
    - exact (redtmwf_refl (ty_conv tyn' hA)).
    - exact (convneu_conv h hA).
  Qed.

  Lemma NatRedTmEq_reflect {Γ : list term} {A : term} :
    [Γ |- A :⤳*: Nat] -> Reflects Γ A (NatRedTmEq (term := term) (Nat := Nat) (Zero := Zero) (Succ := Succ) Γ).
  Proof.
    intros redA n n' _ _ tyn tyn' h.
    assert (hA : [Γ |- A ≅ Nat])
      by (eapply red_whnf_conv; [exact redA|];
        eapply convty_Nat, wfc_wft, tyr_wf_l, redA).
    pose proof (ty_conv tyn hA) as hn; pose proof (ty_conv tyn' hA) as hn'.
    pose proof (convneu_conv h hA) as hc.
    apply (Build_NatRedTmEq _ n n' (redtmwf_refl hn) (redtmwf_refl hn')).
    - apply convtm_convneu; [exact isPosType_Nat|exact hc].
    - constructor; assumption.
  Qed.

  Lemma EmptyRedTmEq_reflect {Γ : list term} {A : term} :
    [Γ |- A :⤳*: Empty] -> Reflects Γ A (EmptyRedTmEq (term := term) (Empty := Empty) Γ).
  Proof.
    intros redA n n' _ _ tyn tyn' h.
    assert (hA : [Γ |- A ≅ Empty])
      by (eapply red_whnf_conv; [exact redA|];
        eapply convty_Empty, wfc_wft, tyr_wf_l, redA).
    pose proof (ty_conv tyn hA) as hn; pose proof (ty_conv tyn' hA) as hn'.
    econstructor; [exact (redtmwf_refl hn)|exact (redtmwf_refl hn')
      |exact hn|exact hn'|exact (convneu_conv h hA)].
  Qed.

  Lemma IdRedTmEq_reflect {Γ : list term} {A B : term} (IA : IdRedTy (term := term) (Id := Id) Γ A B) RT :
    Reflects Γ A (IdRedTmEq (term := term) (Id := Id) (Refl := Refl) IA RT).
  Proof.
    intros n n' _ _ tyn tyn' h.
    pose proof (red_whnf_conv (IdRedTy_redL _ _ _ IA) (IdRedTy_eq _ _ _ IA))
      as hA.
    pose proof (ty_conv tyn hA) as hn; pose proof (ty_conv tyn' hA) as hn'.
    pose proof (convneu_conv h hA) as hc.
    econstructor; [exact (redtmwf_refl hn)|exact (redtmwf_refl hn')| |].
    - apply convtm_convneu; [apply isPosType_Id|exact hc].
    - constructor; assumption.
  Qed.

End NeutralCasesProp.
