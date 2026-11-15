(** The cases of escape for the Prop-valued logical relations of D3 and
    D5 that both systems have, generic over the terms: reducibly
    convertible types of each shape are well-formed and convertible,
    and terms related by each shape's term relation are well-typed and
    convertible. The conversions of the universes, the natural numbers
    and the empty type, of the decodings of convertible codes, and the
    positive types the neutral conversion asks, are hypotheses, at each
    system's own formers. The systems dispatch on their relation and
    keep their other cases.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Escape.v at commit 9ca549d, its escape and
    escapeEqTerm. Moved here from the cases of D3's
    LogicalRelation/Escape.v and its copy in MLTTTarget, with the terms
    made a parameter.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import TermFormers JudgmentNotations GenericJudgments
  GenericProperties TypingBaseProperties ConvTypeBaseProperties ConvTermBaseProperties
  ConvNeuBaseProperties RedTypeProperties RedTermBaseProperties SigIdConvTermProperties
  SigIdGenericConsequences LogRelUniverseProp LogRelNatProp LogRelEmptyProp LogRelIdProp
  LogRelNeutralProp LogRelPiProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.

Section EscapeCasesProp.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {isPosType whne : term -> Type}
    {El : term -> term} {isLift : term -> bool} {Univ : nat -> term}
    {isCode : term -> Set} {Lift : HasLift term}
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

  (** The universes, the natural numbers and the empty type are
      convertible to themselves in every well-formed context; the
      decodings of convertible codes are convertible; and the universes,
      the empty type and the decodings of neutral codes that are not
      lifts are positive. *)
  Hypothesis convty_U : forall Γ j, [|- Γ] -> [Γ |- Univ j ≅ Univ j].
  Hypothesis convty_El : forall Γ j a a', [Γ |- a ≅ a' : Univ j] -> [Γ |- El a ≅ El a'].
  Hypothesis convty_Nat : forall Γ : list term, [|- Γ] -> [Γ |- Nat ≅ Nat].
  Hypothesis convty_Empty : forall Γ : list term, [|- Γ] -> [Γ |- Empty ≅ Empty].
  Hypothesis isPosType_U : forall j, isPosType (Univ j).
  Hypothesis isPosType_El : forall a, whne a -> isLift a = false -> isPosType (El a).
  Hypothesis isPosType_Empty : isPosType Empty.

  Local Notation URedTy := (URedTy (U := Univ)).
  Local Notation URedTmEq := (URedTmEq (U := Univ) (isCode := isCode) (El := El)).
  Local Notation neRedTy := (neRedTy (El := El) (isLift := isLift) (U := Univ)).
  Local Notation NatRedTy := (NatRedTy (term := term) (Nat := Nat)).
  Local Notation NatRedTmEq := (NatRedTmEq (term := term) (Nat := Nat) (Zero := Zero) (Succ := Succ)).
  Local Notation EmptyRedTy := (EmptyRedTy (term := term) (Empty := Empty)).
  Local Notation EmptyRedTmEq := (EmptyRedTmEq (term := term) (Empty := Empty)).
  Local Notation IdRedTy := (IdRedTy (term := term) (Id := Id)).

  (** ** Helpers *)

  (** Types that reduce to convertible types, and terms that reduce to
      convertible terms at a self-convertible type, are well-formed or
      well-typed and convertible. *)

  Lemma escape_red_ty {Γ A B A' B'} :
    [Γ |- A :⤳*: A'] -> [Γ |- B :⤳*: B'] -> [Γ |- A' ≅ B'] ->
    TypeConvWf Γ A B.
  Proof.
    intros ha hb hc; constructor;
      [eapply tyr_wf_l; eassumption | eapply tyr_wf_l; eassumption
      | eapply convty_wfexp; eassumption].
  Qed.

  Lemma escape_red_tm {Γ A A' t u nt nu} :
    [Γ |- A :⤳*: A'] -> [Γ |- A' ≅ A'] ->
    [Γ |- t :⤳*: nt : A'] -> [Γ |- u :⤳*: nu : A'] ->
    [Γ |- nt ≅ nu : A'] ->
    TermConvWf Γ A t u.
  Proof.
    intros hA hA' ht hu htu; constructor.
    1,2: eapply ty_exp; [eapply tmr_wf_l; eassumption | apply hA].
    eapply convtm_wfexp; eassumption.
  Qed.

  (** ** Universes *)

  Lemma escape_U {l Γ A B} (h : URedTy l Γ A B) : TypeConvWf Γ A B.
  Proof.
    destruct h as [j ? redA redB].
    eapply escape_red_ty; [exact redA|exact redB|eapply convty_U, wfc_wft, tyr_wf_l, redA].
  Qed.

  Lemma escapeTm_U {rec l Γ A B t u} (h : URedTy l Γ A B) :
    URedTmEq rec (URedTy_level h) Γ t u -> inhabited (TermConvWf Γ A t u).
  Proof.
    destruct h as [j ? redA redB]; intros hR; cbn in *.
    destruct (URedTmEq_code hR) as [[te redt] [ue redu] htu]; cbn in *.
    constructor; eapply escape_red_tm; [exact redA
      |eapply convty_U, wfc_wft, tyr_wf_l, redA
      |exact redt|exact redu|exact htu].
  Qed.
  (** ** Neutral types *)

  Lemma escape_ne {Γ A B} (h : neRedTy Γ A B) : TypeConvWf Γ A B.
  Proof.
    destruct h as [nL nR redA redB liftL liftR kL neL kR neR eqn].
    eapply escape_red_ty; [exact redA|exact redB|exact eqn].
  Qed.

  Lemma escapeTm_ne {Γ A B t u} (h : neRedTy Γ A B) :
    neRedTmEq Γ (El (neRedTy_tyL _ _ _ h)) t u -> inhabited (TermConvWf Γ A t u).
  Proof.
    destruct h as [nL nR redA redB liftL liftR kL neL kR neR eqn]; cbn.
    intros [tL tR redt redu htu]; constructor.
    eapply escape_red_tm; [exact redA| |exact redt|exact redu|].
    + eapply convty_El, convtm_convneu; [apply isPosType_U|exact neL].
    + eapply convtm_convneu; [|exact htu]; apply isPosType_El;
        [eapply convneu_whne; exact neL|exact liftL].
  Qed.

  (** ** Dependent products and sums *)

  (** Π and Σ alike, at their reducts. *)

  Lemma escape_param {T Γ A B} (P : ParamRedTy T Γ A B) : TypeConvWf Γ A B.
  Proof. eapply escape_red_ty; [exact (redL _ _ _ _ P)|exact (redR _ _ _ _ P)|exact (eq _ _ _ _ P)]. Qed.

  Lemma escapeTm_param {T Γ A B t u nfL nfR} (P : ParamRedTy T Γ A B) :
    [Γ |- t :⤳*: nfL : outTy P] -> [Γ |- u :⤳*: nfR : outTy P] -> [Γ |- nfL ≅ nfR : outTy P] ->
    inhabited (TermConvWf Γ A t u).
  Proof.
    intros redt redu htu; constructor.
    eapply escape_red_tm; [exact (redL _ _ _ _ P)| |exact redt|exact redu|exact htu].
    etransitivity; [exact (eq _ _ _ _ P)|symmetry; exact (eq _ _ _ _ P)].
  Qed.

  (** ** Natural numbers and the empty type *)

  Lemma escape_Nat {Γ A B} (h : NatRedTy Γ A B) : TypeConvWf Γ A B.
  Proof.
    destruct h as [redA redB]; eapply escape_red_ty; [eassumption|eassumption|].
    eapply convty_Nat; eapply wfc_wft, tyr_wf_l; eassumption.
  Qed.

  Lemma escapeTm_Nat {Γ A B t u} (h : NatRedTy Γ A B) :
    NatRedTmEq Γ t u -> inhabited (TermConvWf Γ A t u).
  Proof.
    destruct h as [redA]; intros [?? nfL nfR redt redu htu]; constructor.
    eapply escape_red_tm; [exact redA| |exact redt|exact redu|exact htu].
    eapply convty_Nat; eapply wfc_wft, tyr_wf_l; eassumption.
  Qed.

  Lemma escape_Empty {Γ A B} (h : EmptyRedTy Γ A B) : TypeConvWf Γ A B.
  Proof.
    destruct h as [redA redB]; eapply escape_red_ty; [eassumption|eassumption|].
    eapply convty_Empty; eapply wfc_wft, tyr_wf_l; eassumption.
  Qed.

  Lemma escapeTm_Empty {Γ A B t u} (h : EmptyRedTy Γ A B) :
    EmptyRedTmEq Γ t u -> inhabited (TermConvWf Γ A t u).
  Proof.
    destruct h as [redA]; intros [nfL nfR redt redu ?? htu]; constructor.
    eapply escape_red_tm; [exact redA| |exact redt|exact redu|].
    + eapply convty_Empty; eapply wfc_wft, tyr_wf_l; eassumption.
    + eapply convtm_convneu; [apply isPosType_Empty|exact htu].
  Qed.

  (** ** Identity types *)

  (** At the reducts of the terms. *)

  Lemma escape_Id {Γ A B} (h : IdRedTy Γ A B) : TypeConvWf Γ A B.
  Proof.
    eapply escape_red_ty;
      [exact (IdRedTy_redL _ _ _ h)|exact (IdRedTy_redR _ _ _ h)|exact (IdRedTy_eq _ _ _ h)].
  Qed.

  Lemma escapeTm_Id {Γ A B t u nfL nfR} (h : IdRedTy Γ A B) :
    [Γ |- t :⤳*: nfL : IdRedTy_outTy h] -> [Γ |- u :⤳*: nfR : IdRedTy_outTy h] ->
    [Γ |- nfL ≅ nfR : IdRedTy_outTy h] -> inhabited (TermConvWf Γ A t u).
  Proof.
    intros redt redu htu; constructor.
    eapply escape_red_tm; [exact (IdRedTy_redL _ _ _ h)| |exact redt|exact redu|exact htu].
    etransitivity; [exact (IdRedTy_eq _ _ _ h)|symmetry; exact (IdRedTy_eq _ _ _ h)].
  Qed.

End EscapeCasesProp.
