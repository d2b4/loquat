(** The cases of normalisation for the Prop-valued logical relations of
    D3 and D5 that both systems have, generic over the terms: types
    related by each shape, and terms related by each shape's term
    relation, have typed reductions to weak-head normal forms, so they
    normalise. That the shapes' normal forms of types are weak-head
    normal, and so are codes, are hypotheses, at each system's own
    formers. The systems dispatch on their relation and keep their
    other cases.

    Source: Written here, following the escape lemma of D3's
    LogicalRelation/Escape.v, by the same cases on the relation; LogRel-Coq
    (Adjedj, Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à
    la Coq, CPP 2024) derives normalisation from a second instance of
    its interface instead. Moved here from the cases of D3's
    LogicalRelation/Normalising.v and its copy in MLTTTarget, with the
    terms made a parameter.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import CRelationClasses.
From Loquat.LibLogRel Require Import Utils TermFormers JudgmentNotations GenericJudgments
  ConvNeuBaseProperties RedTypeProperties RedTermBaseProperties GenericDeterminism
  NormalisationDefinition LogRelUniverseProp LogRelNeutralProp LogRelPiProp LogRelSigProp
  LogRelNatProp LogRelEmptyProp LogRelIdProp LogRelTransitivityParamProp
  LogRelTransitivityCasesProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.

Section NormalisingCases.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {isType whne : term -> Type} {red : term -> term -> Set}
    (* in Set, where the systems' instances of the universe polymorphic
       class WhTermLaws are *)
    {whnf : term -> Set}
    {U : nat -> term} {El : term -> term} {isLift : term -> bool} {isCode : term -> Set}
    {Lift : HasLift term} {Nat Empty : term}
    `{Prod : HasProd term} `{Lam : HasLam term} `{App : HasApp term}
    `{Zero : HasZero term} `{Succ : HasSucc term}
    `{Sig : HasSig term} `{Pair : HasPair term} `{Fst : HasFst term}
    `{Snd : HasSnd term} `{Id : HasId term} `{Refl : HasRefl term} `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}
    `{!ConvNeuBaseProperties (term := term) (whne := whne) (ta := ta)}
    `{!RedTypeProperties (term := term) (red := red) (ta := ta)}
    `{!RedTermBaseProperties (term := term) (red := red) (ta := ta)}
    `{!WhRedLaws isType whnf whne red} `{!WhTermLaws whnf}.

  Local Notation normalising := (@normalising term red whnf).
  Local Notation URedTy := (URedTy (U := U)).
  Local Notation URedTmEq := (URedTmEq (U := U) (isCode := isCode) (El := El)).
  Local Notation neRedTy := (neRedTy (El := El) (isLift := isLift) (U := U)).
  Local Notation PiRedTmEq := (PiRedTmEq (Lam := Lam) (App := App)).
  Local Notation SigRedTmEq := (SigRedTmEq (Pair := Pair) (Fst := Fst) (Snd := Snd)).
  Local Notation NatRedTy := (NatRedTy (Nat := Nat)).
  Local Notation NatRedTmEq := (NatRedTmEq (Nat := Nat) (Zero := Zero) (Succ := Succ)).
  Local Notation EmptyRedTy := (EmptyRedTy (Empty := Empty)).
  Local Notation EmptyRedTmEq := (EmptyRedTmEq (Empty := Empty)).
  Local Notation IdRedTy := (IdRedTy (Id := Id)).
  Local Notation IdRedTmEq := (IdRedTmEq (Id := Id) (Refl := Refl)).

  (** ** Helpers *)

  (** A type or term with a typed reduction to a weak-head normal form
      normalises. *)
  Lemma redty_norm {Γ A A'} :
    [Γ |- A :⤳*: A'] -> whnf A' -> normalising A.
  Proof. intros h hnf; exists A'; [exact (redty_sound (tyr_wf_red h))|exact hnf]. Qed.

  Lemma redty_norm2 {Γ A B A' B'} :
    [Γ |- A :⤳*: A'] -> [Γ |- B :⤳*: B'] -> whnf A' -> whnf B' ->
    inhabited (normalising A × normalising B).
  Proof. intros hA hB wA wB; constructor; split; eapply redty_norm; eassumption. Qed.

  Lemma redtm_norm {Γ A t t'} :
    [Γ |- t :⤳*: t' : A] -> whnf t' -> normalising t.
  Proof. intros h hnf; exists t'; [exact (redtm_sound (tmr_wf_red h))|exact hnf]. Qed.

  Lemma redtm_norm2 {Γ A t u t' u'} :
    [Γ |- t :⤳*: t' : A] -> [Γ |- u :⤳*: u' : A] -> inhabited (whnf t') -> inhabited (whnf u') ->
    inhabited (normalising t × normalising u).
  Proof.
    intros ht hu [wt] [wu]; constructor; split; eapply redtm_norm; eassumption.
  Qed.

  (** Both sides of a neutral conversion are weak-head normal. *)
  Lemma convneu_whnf {Γ A t u} :
    [Γ |- t ~ u : A] -> inhabited (whnf t) /\ inhabited (whnf u).
  Proof.
    intros h; split; constructor; apply whnf_of_whne; [exact (convneu_whne h)|].
    exact (convneu_whne (symmetry h)).
  Qed.

  (** ** Types *)

  (** Each shape reduces its types to a universe, a decoding of a
      neutral that is not a lift, or a type former, weak-head normal by
      the hypotheses at each. *)
  Lemma URedTy_norm {l Γ A B} : (forall j, whnf (U j)) ->
    URedTy l Γ A B -> inhabited (normalising A × normalising B).
  Proof. intros w [j ? redA redB]; exact (redty_norm2 redA redB (w j) (w j)). Qed.

  Lemma neRedTy_norm {Γ A B} :
    (forall n, whne n -> isLift n = false -> whnf (El n)) ->
    neRedTy Γ A B -> inhabited (normalising A × normalising B).
  Proof.
    intros w [nL nR redA redB liftL liftR kL neL kR neR _].
    exact (redty_norm2 redA redB (w _ (convneu_whne neL) liftL) (w _ (convneu_whne neR) liftR)).
  Qed.

  Lemma ParamRedTy_norm {T Γ A B} : (forall F G, whnf (T F G)) ->
    ParamRedTy T Γ A B -> inhabited (normalising A × normalising B).
  Proof. intros w [???? redA redB]; exact (redty_norm2 redA redB (w _ _) (w _ _)). Qed.

  Lemma NatRedTy_norm {Γ A B} : whnf Nat ->
    NatRedTy Γ A B -> inhabited (normalising A × normalising B).
  Proof. intros w [redA redB]; exact (redty_norm2 redA redB w w). Qed.

  Lemma EmptyRedTy_norm {Γ A B} : whnf Empty ->
    EmptyRedTy Γ A B -> inhabited (normalising A × normalising B).
  Proof. intros w [redA redB]; exact (redty_norm2 redA redB w w). Qed.

  Lemma IdRedTy_norm {Γ A B} : (forall T x y, whnf (Id T x y)) ->
    IdRedTy Γ A B -> inhabited (normalising A × normalising B).
  Proof. intros w [?????? redA redB]; exact (redty_norm2 redA redB (w _ _ _) (w _ _ _)). Qed.

  (** ** Terms *)

  (** Each shape's term relation reduces its terms to a code, a
      neutral, or a term in weak-head normal form of the type's
      former. *)
  Lemma URedTmEq_norm {rec j Γ t u} : (forall c, isCode c -> whnf c) ->
    URedTmEq rec j Γ t u -> inhabited (normalising t × normalising u).
  Proof.
    intros w h; destruct (URedTmEq_code h) as [[te redt codet] [ue redu codeu] _].
    exact (redtm_norm2 redt redu (inhabits (w _ codet)) (inhabits (w _ codeu))).
  Qed.

  Lemma neRedTmEq_norm {Γ T t u} :
    neRedTmEq Γ T t u -> inhabited (normalising t × normalising u).
  Proof.
    intros [tL tR redt redu htu]; destruct (convneu_whnf htu) as [wt wu].
    exact (redtm_norm2 redt redu wt wu).
  Qed.

  Lemma PiRedTmEq_norm {Γ A B} {ΠA : ParamRedTy Prod Γ A B} {RA RB t u} :
    PiRedTmEq ΠA RA RB t u -> inhabited (normalising t × normalising u).
  Proof.
    intros [nfL nfR redt redu funL funR _ _].
    exact (redtm_norm2 redt redu (isLRFunProp_whnf funL) (isLRFunProp_whnf funR)).
  Qed.

  Lemma SigRedTmEq_norm {Γ A B} {ΣA : ParamRedTy Sig Γ A B} {RA RB t u} :
    SigRedTmEq ΣA RA RB t u -> inhabited (normalising t × normalising u).
  Proof.
    intros [nfL nfR redt redu pairL pairR _ _ _].
    exact (redtm_norm2 redt redu (isLRPairProp_whnf pairL) (isLRPairProp_whnf pairR)).
  Qed.

  Lemma NatRedTmEq_norm {Γ t u} :
    NatRedTmEq Γ t u -> inhabited (normalising t × normalising u).
  Proof.
    intros [? ? nfL nfR redt redu _ prop]; destruct (NatPropEq_whnf prop) as [wt wu].
    exact (redtm_norm2 redt redu wt wu).
  Qed.

  Lemma EmptyRedTmEq_norm {Γ t u} :
    EmptyRedTmEq Γ t u -> inhabited (normalising t × normalising u).
  Proof.
    intros [nfL nfR redt redu _ _ htu]; destruct (convneu_whnf htu) as [wt wu].
    exact (redtm_norm2 redt redu wt wu).
  Qed.

  Lemma IdRedTmEq_norm {Γ A B} {IA : IdRedTy Γ A B} {RT t u} :
    IdRedTmEq IA RT t u -> inhabited (normalising t × normalising u).
  Proof.
    intros [nfL nfR redt redu _ prop]; destruct (IdPropEq_whnf prop) as [wt wu].
    exact (redtm_norm2 redt redu wt wu).
  Qed.

End NormalisingCases.
