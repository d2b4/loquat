(** The cases of weak-head expansion for the Prop-valued logical
    relations of D3 and D5 that both systems have, generic over the
    terms: each shape's data of a type carried to a type that reduces to
    the left one ([*_redSubst]), with the term relations of Π, Σ and
    identity types equivalent at the two data; and each shape's term
    relation closed under reduction of the left term at the left type
    ([*_redSubstTm]). The conversions of the natural numbers and of the
    empty type with themselves are hypotheses, at each system's own
    formers. The systems dispatch on their relation and keep the
    universe's term case, which reduces lifted codes, and their other
    cases.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Reduction.v at commit 9ca549d, its redSubst
    and redSubstLeftTmEq. Moved here from the cases of D3's
    LogicalRelation/Reduction.v and its copy in MLTTTarget, with the
    terms made a parameter.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import JudgmentNotations GenericJudgments GenericProperties
  TypingBaseProperties ConvTypeBaseProperties RedTypeProperties RedTermBaseProperties
  LogRelUniverseProp LogRelNatProp LogRelEmptyProp LogRelIdProp LogRelNeutralProp
  LogRelPreludeProp LogRelPiProp LogRelSigProp LogRelIrrelevancePartsProp LogRelNeutralCasesProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.

Section ReductionCasesProp.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {El : term -> term} {isLift : term -> bool} {Univ : nat -> term}
    {red : term -> term -> Set}
    {Prod Lam App : term -> term -> term}
    {Sig : term -> term -> term} {Pair : term -> term -> term -> term -> term}
    {Fst Snd : term -> term}
    {Nat Zero : term} {Succ : term -> term} {Empty : term}
    {Id : term -> term -> term -> term} {Refl : term -> term -> term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}
    `{!WfContextProperties (term := term) (ta := ta)}
    `{!TypingBaseProperties (term := term) (ta := ta)}
    `{!ConvTypeBaseProperties (term := term) (ta := ta)}
    `{!RedTypeProperties (term := term) (red := red) (ta := ta)}
    `{!RedTermBaseProperties (term := term) (red := red) (ta := ta)}.

  Local Notation URedTy := (URedTy (U := Univ)).
  Local Notation neRedTy := (neRedTy (El := El) (isLift := isLift) (U := Univ)).
  Local Notation NatRedTy := (NatRedTy (term := term) (Nat := Nat)).
  Local Notation NatRedTmEq := (NatRedTmEq (term := term) (Nat := Nat) (Zero := Zero) (Succ := Succ)).
  Local Notation EmptyRedTy := (EmptyRedTy (term := term) (Empty := Empty)).
  Local Notation EmptyRedTmEq := (EmptyRedTmEq (term := term) (Empty := Empty)).
  Local Notation IdRedTy := (IdRedTy (term := term) (Id := Id)).
  Local Notation PiRedTmEq := (PiRedTmEq (Lam := Lam) (App := App)).
  Local Notation SigRedTmEq := (SigRedTmEq (Pair := Pair) (Fst := Fst) (Snd := Snd)).
  Local Notation IdRedTmEq := (IdRedTmEq (term := term) (Id := Id) (Refl := Refl)).

  (** ** Types *)

  (** Each shape's data, at a left type that reduces to the left one. *)

  Definition URedTy_redSubst {l Γ A A' B} (h : URedTy l Γ A B) (hred : [Γ |- A' ⤳* A]) :
    URedTy l Γ A' B :=
    {| URedTy_level := URedTy_level h; URedTy_lt := URedTy_lt h;
       URedTy_redL := red_redtywf_trans hred (URedTy_redL h);
       URedTy_redR := URedTy_redR h |}.

  Definition neRedTy_redSubst {Γ A A' B} (h : neRedTy Γ A B) (hred : [Γ |- A' ⤳* A]) :
    neRedTy Γ A' B :=
    {| neRedTy_redL := red_redtywf_trans hred (neRedTy_redL _ _ _ h);
       neRedTy_redR := neRedTy_redR _ _ _ h; neRedTy_liftL := neRedTy_liftL _ _ _ h;
       neRedTy_liftR := neRedTy_liftR _ _ _ h; neRedTy_neL := neRedTy_neL _ _ _ h;
       neRedTy_neR := neRedTy_neR _ _ _ h; neRedTy_eq := neRedTy_eq _ _ _ h |}.

  Definition ParamRedTy_redSubst {T Γ A A' B} (P : ParamRedTy T Γ A B) (hred : [Γ |- A' ⤳* A]) :
    ParamRedTy T Γ A' B :=
    {| redL := red_redtywf_trans hred (redL _ _ _ _ P); redR := redR _ _ _ _ P;
       domTyL := domTyL _ _ _ _ P; codTyL := codTyL _ _ _ _ P;
       domTyR := domTyR _ _ _ _ P; codTyR := codTyR _ _ _ _ P;
       eqdom := eqdom _ _ _ _ P; eq := eq _ _ _ _ P |}.

  Definition NatRedTy_redSubst {Γ A A' B} (h : NatRedTy Γ A B) (hred : [Γ |- A' ⤳* A]) :
    NatRedTy Γ A' B :=
    {| NatRedTy_redL := red_redtywf_trans hred (NatRedTy_redL _ _ _ h);
       NatRedTy_redR := NatRedTy_redR _ _ _ h |}.

  Definition EmptyRedTy_redSubst {Γ A A' B} (h : EmptyRedTy Γ A B) (hred : [Γ |- A' ⤳* A]) :
    EmptyRedTy Γ A' B :=
    {| EmptyRedTy_redL := red_redtywf_trans hred (EmptyRedTy_redL _ _ _ h);
       EmptyRedTy_redR := EmptyRedTy_redR _ _ _ h |}.

  Definition IdRedTy_redSubst {Γ A A' B} (h : IdRedTy Γ A B) (hred : [Γ |- A' ⤳* A]) :
    IdRedTy Γ A' B :=
    {| IdRedTy_redL := red_redtywf_trans hred (IdRedTy_redL _ _ _ h);
       IdRedTy_redR := IdRedTy_redR _ _ _ h; IdRedTy_eq := IdRedTy_eq _ _ _ h |}.

  (** The term relations of Π, Σ and identity types are equivalent at
      the two data, whose left parts are equal. *)

  Lemma PiRedTmEq_redSubst {Γ A A' B} (P : ParamRedTy Prod Γ A B) (hred : [Γ |- A' ⤳* A])
    (RA : DomRel Γ) (RB : CodRel Γ) :
    RelEquiv (PiRedTmEq P RA RB) (PiRedTmEq (ParamRedTy_redSubst P hred) RA RB).
  Proof.
    intros t u; split; apply PiRedTmEq_irrel_impl; try reflexivity; intros; apply RelEquiv_refl.
  Qed.

  Lemma SigRedTmEq_redSubst {Γ A A' B} (P : ParamRedTy Sig Γ A B) (hred : [Γ |- A' ⤳* A])
    (RA : DomRel Γ) (RB : CodRel Γ) :
    RelEquiv (SigRedTmEq P RA RB) (SigRedTmEq (ParamRedTy_redSubst P hred) RA RB).
  Proof.
    intros t u; split; apply SigRedTmEq_irrel_impl; try reflexivity; intros; apply RelEquiv_refl.
  Qed.

  Lemma IdRedTmEq_redSubst {Γ A A' B} (h : IdRedTy Γ A B) (hred : [Γ |- A' ⤳* A])
    (RT : term -> term -> Prop) :
    RelEquiv (IdRedTmEq h RT) (IdRedTmEq (IdRedTy_redSubst h hred) RT).
  Proof.
    intros t u; split; apply IdRedTmEq_irrel_impl; try reflexivity; apply RelEquiv_refl.
  Qed.

  (** ** Terms *)

  (** Each shape's term relation, at a left term that reduces to the
      left one at the left type. *)

  Lemma neRedTmEq_redSubstTm {Γ A B t u v} (h : neRedTy Γ A B) :
    neRedTmEq Γ (neRedTy_ty h) u v -> [Γ |- t ⤳* u : A] -> neRedTmEq Γ (neRedTy_ty h) t v.
  Proof.
    intros [tL tR redt redu eq] hred.
    apply (Build_neRedTmEq _ _ _ _ tL tR); [|exact redu|exact eq].
    eapply red_redtmwf_trans; [|exact hred|exact redt].
    exact (red_whnf_conv (neRedTy_redL _ _ _ h) (neRedTy_eq _ _ _ h)).
  Qed.

  Lemma PiRedTmEq_redSubstTm {Γ A B t u v} (P : ParamRedTy Prod Γ A B) (RA : DomRel Γ)
    (RB : CodRel Γ) :
    PiRedTmEq P RA RB u v -> [Γ |- t ⤳* u : A] -> PiRedTmEq P RA RB t v.
  Proof.
    intros [nfL nfR redt redu funL funR htu eqApp] hred.
    apply (Build_PiRedTmEq _ _ _ _ _ _ _ _ nfL nfR); try assumption.
    eapply red_redtmwf_trans; [|exact hred|exact redt].
    exact (red_whnf_conv (redL _ _ _ _ P) (eq _ _ _ _ P)).
  Qed.

  Lemma SigRedTmEq_redSubstTm {Γ A B t u v} (P : ParamRedTy Sig Γ A B) (RA : DomRel Γ)
    (RB : CodRel Γ) :
    SigRedTmEq P RA RB u v -> [Γ |- t ⤳* u : A] -> SigRedTmEq P RA RB t v.
  Proof.
    intros [nfL nfR redt redu pairL pairR htu eqFst eqSnd] hred.
    apply (Build_SigRedTmEq _ _ _ _ _ _ _ _ nfL nfR); try assumption.
    eapply red_redtmwf_trans; [|exact hred|exact redt].
    exact (red_whnf_conv (redL _ _ _ _ P) (eq _ _ _ _ P)).
  Qed.

  Lemma IdRedTmEq_redSubstTm {Γ A B t u v} (h : IdRedTy Γ A B) (RT : term -> term -> Prop) :
    IdRedTmEq h RT u v -> [Γ |- t ⤳* u : A] -> IdRedTmEq h RT t v.
  Proof.
    intros [nfL nfR redt redu eq prop] hred.
    econstructor; [|exact redu|exact eq|exact prop].
    eapply red_redtmwf_trans; [|exact hred|exact redt].
    exact (red_whnf_conv (IdRedTy_redL _ _ _ h) (IdRedTy_eq _ _ _ h)).
  Qed.

  (** The natural numbers and the empty type are convertible to
      themselves in every well-formed context. *)
  Hypothesis convty_Nat : forall Γ : list term, [|- Γ] -> [Γ |- Nat ≅ Nat].
  Hypothesis convty_Empty : forall Γ : list term, [|- Γ] -> [Γ |- Empty ≅ Empty].

  Lemma NatRedTmEq_redSubstTm {Γ A B t u v} (h : NatRedTy Γ A B) :
    NatRedTmEq Γ u v -> [Γ |- t ⤳* u : A] -> NatRedTmEq Γ t v.
  Proof.
    destruct h as [redA]; intros [t' u' nfL nfR redt redu eq prop] hred.
    apply (Build_NatRedTmEq _ nfL nfR); try assumption.
    eapply red_redtmwf_trans; [|exact hred|exact redt].
    eapply red_whnf_conv; [exact redA|].
    eapply convty_Nat, wfc_wft, tyr_wf_l, redA.
  Qed.

  Lemma EmptyRedTmEq_redSubstTm {Γ A B t u v} (h : EmptyRedTy Γ A B) :
    EmptyRedTmEq Γ u v -> [Γ |- t ⤳* u : A] -> EmptyRedTmEq Γ t v.
  Proof.
    destruct h as [redA]; intros [nfL nfR redt redu tyL tyR eq] hred.
    econstructor; [|exact redu|exact tyL|exact tyR|exact eq].
    eapply red_redtmwf_trans; [|exact hred|exact redt].
    eapply red_whnf_conv; [exact redA|].
    eapply convty_Empty, wfc_wft, tyr_wf_l, redA.
  Qed.

End ReductionCasesProp.
