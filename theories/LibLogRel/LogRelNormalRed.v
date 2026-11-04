(** Normalized witnesses of reducibility for the systems built from
    LogRel-Coq that have Σ and identity types, generic over the terms:
    a reducible type already in weak-head normal form has a witness
    whose reducts are the type itself.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/NormalRed.v at commit 9ca549d. Moved here
    from the copies of LogicalRelation/NormalRed.v in MLTTSigmaId and
    MLTTSigmaId_WeakJ, with the terms made a parameter, the term formers
    found by instance resolution (LibLogRel.TermFormers), the injection of
    an equation between types by the injectivity laws of
    LibLogRel.TermFormerLaws, and the proof that a type former is in
    weak-head normal form by LibLogRel.LogRelWhRedTy's isType laws.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel.Utils, LibLogRel.Tactics, LibLogRel.TermFormers,
    LibLogRel.JudgmentNotations, LibLogRel.GenericJudgments,
    LibLogRel.GenericProperties, the property classes of
    LibLogRel.TypingBaseProperties, LibLogRel.ConvTypeBaseProperties,
    LibLogRel.ConvTermBaseProperties, LibLogRel.ConvNeuBaseProperties,
    LibLogRel.RedTypeProperties, LibLogRel.RedTermBaseProperties,
    LibLogRel.SigIdTypeProperties, LibLogRel.SigIdTypingProperties,
    LibLogRel.SigIdConvTermProperties and LibLogRel.SigIdRedTermProperties,
    LibLogRel.SigIdGenericConsequences, LibLogRel.GenericDeterminism,
    LibLogRel.NotationsLogRel, LibLogRel.LogRelPrelude, .LogRelUniverse,
    .LogRelNe, .LogRelPoly, .LogRelPi, .LogRelNat, .LogRelEmpty, .LogRelSig,
    .LogRelId, .LogRelDef, .LogRelHelper, .LogRelHelperId, .LogRelInduction,
    LibLogRel.LogRelWhRedTy, LibLogRel.LogRelWhRedTyHelper,
    LibLogRel.LogRelWhRedTm, LibLogRel.LogRelWhRedTmHelper,
    LibLogRel.LogRelEscape, LibLogRel.LogRelInversion, LibLogRel.LogRelFold,
    LibLogRel.LogRelIrrelevanceSigId, LibLogRel.LogRelIrrelevance,
    LibLogRel.LogRelSymmetry, LibLogRel.LogRelTransitivityLemmas,
    LibLogRel.LogRelTransitivityLemmasSigId, LibLogRel.LogRelTransitivity,
    LibLogRel.LogRelTransitivityConsequences, LibLogRel.PackedPER,
    LibLogRel.TermFormerLaws, LibLogRel.Syntax.RenamingLaws,
    LibLogRel.Syntax.SubstitutionLaws,
    LibLogRel.AutoSubst, Equations, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
(** Loaded for the rewriting schemes of eq that they declare, which
    subst would otherwise declare inside the polymorphic section below,
    where it cannot. *)
From Stdlib Require EqdepFacts.
From Equations.Prop Require EqDecInstances.
From Loquat.LibLogRel Require Import Utils Tactics TermFormers TermFormerLaws
  JudgmentNotations GenericJudgments GenericProperties TypingBaseProperties
  ConvTypeBaseProperties ConvTermBaseProperties ConvNeuBaseProperties
  RedTypeProperties RedTermBaseProperties SigIdTypingProperties
  SigIdConvTermProperties SigIdRedTermProperties SigIdTypeProperties
  SigIdGenericConsequences GenericDeterminism NotationsLogRel LogRelPrelude
  LogRelUniverse LogRelNe LogRelPoly LogRelPi LogRelNat LogRelEmpty LogRelSig
  LogRelId LogRelDef LogRelHelper LogRelHelperId LogRelInduction
  LogRelWhRedTy LogRelWhRedTyHelper LogRelWhRedTm LogRelWhRedTmHelper
  LogRelEscape LogRelInversion LogRelFold LogRelIrrelevanceSigId
  LogRelIrrelevance LogRelSymmetry LogRelTransitivityLemmas
  LogRelTransitivityLemmasSigId LogRelTransitivity
  LogRelTransitivityConsequences PackedPER.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

(** A type that is neutral, or whose head is Π, Σ or an identity type,
    is in weak-head normal form. The rows' gen_typing proves it by hints
    on their constructors, which the library does not have. *)
Ltac whnf_type :=
  first [eapply whnf_of_whne; assumption
    | eapply whnf_of_isType; first [exact isType_Prod | exact isType_Sig
      | exact isType_Id]].

Ltac redSubst t :=
  repeat lazymatch goal with
  | [H : [_ |- ?X :⤳*: ?Y] |- _] =>
    try (unify t X;
      assert (eeqsubst : X = Y) by (eapply redtywf_whnf; [exact H | whnf_type]);
      try (first [apply Prod_inj in eeqsubst as [? ?]
        | apply Sig_inj in eeqsubst as [? ?]
        | apply Id_inj in eeqsubst as [[? ?] ?]]); subst); block H
  end; unblock.

Section Normalization.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {SLaws : SubstitutionLaws term}
    {isPosType whnf whne : term -> Type}
    {red : term -> term -> Set} {elimSuccHypTy : term -> term}
    `{U : HasU term} `{isType : HasIsType term} `{Rel : HasRel term}
    `{Prod : HasProd term} `{Lam : HasLam term} `{App : HasApp term}
    `{Nat : HasNat term} `{Zero : HasZero term} `{Succ : HasSucc term}
    `{NatElim : HasNatElim term} `{Empty : HasEmpty term}
    `{EmptyElim : HasEmptyElim term}
    `{Sig : HasSig term} `{Pair : HasPair term} `{Fst : HasFst term}
    `{Snd : HasSnd term} `{Id : HasId term} `{Refl : HasRefl term}
    `{IdElim : HasIdElim term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}
    `{!WhTypeLaws isType isPosType whne}
    `{!WhRedLaws isType whnf whne red}
    `{!WhTermLaws whnf}
    `{!WfContextProperties (term := term) (ta := ta)}
    `{!WfTypeBaseProperties (term := term) (ta := ta)}
    `{!WfTypeUnivProperties (term := term) (U := U) (ta := ta)}
    `{!TypingBaseProperties (term := term) (ta := ta)}
    `{!ConvTypeBaseProperties (term := term) (ta := ta)}
    `{!ConvTypeUnivProperties (term := term) (U := U) (ta := ta)}
    `{!ConvTermBaseProperties (term := term) (ta := ta)}
    `{!ConvNeuBaseProperties (term := term) (whne := whne) (ta := ta)}
    `{!RedTypeProperties (term := term) (red := red) (ta := ta)}
    `{!RedTypeTermProperties (term := term) (U := U) (ta := ta)}
    `{!RedTermBaseProperties (term := term) (red := red) (ta := ta)}
    `{!WfTypeProperties (term := term) (ta := ta)}
    `{!ConvTypeProperties (term := term) (ta := ta)}
    `{!TypingProperties (term := term) (elimSuccHypTy := elimSuccHypTy)
      (ta := ta)}
    `{!TypingUnivProperties (term := term) (U := U) (ta := ta)}
    `{!ConvTermProperties (term := term) (isPosType := isPosType) (ta := ta)}
    `{!ConvTermUnivProperties (term := term) (U := U) (ta := ta)}
    `{!RedTermProperties (term := term) (elimSuccHypTy := elimSuccHypTy)
      (ta := ta)}
    `{!TypeHeadLaws isType whne}
    `{!TermFormerLaws whne}.

  #[local] Existing Instance perLRTm.

Program Definition normRedNe0 {Γ A B}
  (h : neRedTy (term := term) (U := U) Γ A B) (wh : whne A) :
  neRedTy (term := term) (U := U) Γ A B :=
  {| neRedTy.tyL := A ; neRedTy.tyR := h.(neRedTy.tyR)|}.
Next Obligation.
  pose proof (LRne_ zero h); escape; now eapply redtywf_refl.
Qed.
Next Obligation. now destruct h. Qed.
Next Obligation. destruct h; cbn; now redSubst A. Qed.


Program Definition normRedΠl {Γ F G B l} (h : [Γ ||-Π<l> Prod F G ≅ B])
  : [Γ ||-Π<l> Prod F G ≅ B] :=
  {| ParamRedTy.domL := F ;
     ParamRedTy.codL := G ;
     ParamRedTy.domR := h.(ParamRedTy.domR) ;
     ParamRedTy.codR := h.(ParamRedTy.codR) ; |}.
Solve All Obligations with
  (intros ; destruct h as [???? [] ?]; tea; cbn; redSubst (Prod F G); tea ;
    constructor; tea; eapply redtywf_refl; gtyping).

Program Definition normRedΠr {Γ A F G l} (h : [Γ ||-Π<l> A ≅ Prod F G ])
  : [Γ ||-Π<l> A ≅ Prod F G] :=
  {| ParamRedTy.domR := F ;
     ParamRedTy.codR := G ;
     ParamRedTy.domL := h.(ParamRedTy.domL) ;
     ParamRedTy.codL := h.(ParamRedTy.codL) ; |}.
Solve All Obligations with
  (intros ; destruct h as [???? ? []]; tea; cbn; redSubst (Prod F G); tea ;
    constructor; tea; eapply redtywf_refl; gtyping).

Program Definition normRedΣl {Γ F G B l} (h : [Γ ||-Σ<l> Sig F G ≅ B])
  : [Γ ||-Σ<l> Sig F G ≅ B] :=
  {| ParamRedTy.domL := F ;
     ParamRedTy.codL := G ;
     ParamRedTy.domR := h.(ParamRedTy.domR) ;
     ParamRedTy.codR := h.(ParamRedTy.codR) ; |}.
Solve All Obligations with
  (intros ; destruct h as [???? [] ?]; tea; cbn; redSubst (Sig F G); tea ;
    constructor; tea; eapply redtywf_refl; gtyping).

Program Definition normRedΣr {Γ F G B l} (h : [Γ ||-Σ<l> B ≅ Sig F G])
  : [Γ ||-Σ<l> B ≅ Sig F G ] :=
  {| ParamRedTy.domR := F ;
     ParamRedTy.codR := G ;
     ParamRedTy.domL := h.(ParamRedTy.domL) ;
     ParamRedTy.codL := h.(ParamRedTy.codL) ; |}.
Solve All Obligations with
  (intros ; destruct h as [???? ? []]; tea; cbn; redSubst (Sig F G); tea ;
    constructor; tea; eapply redtywf_refl; gtyping).


Definition normRedΠ {Γ F F' G G' l} (h : [Γ ||-<l> Prod F G ≅ Prod F' G']) : [Γ ||-Π<l> Prod F G ≅ Prod F' G'] :=
  normRedΠr (normRedΠl (invLRΠ h)).

Definition normRedΣ {Γ F F' G G' l} (h : [Γ ||-<l> Sig F G ≅ Sig F' G']) : [Γ ||-Σ<l> Sig F G ≅ Sig F' G'] :=
  normRedΣr (normRedΣl (invLRΣ h)).


#[program]
Definition normRedIdl {Γ A x y B l} (h : [Γ ||-Id<l> Id A x y ≅ B])
  : [Γ ||-Id<l> Id A x y ≅ B] :=
  {| IdRedTy.tyL := A ; IdRedTy.lhsL := x ; IdRedTy.rhsL := y ;
     IdRedTy.tyR := h.(IdRedTy.tyR) ; IdRedTy.lhsR := h.(IdRedTy.lhsR) ; IdRedTy.rhsR := h.(IdRedTy.rhsR) ; |}.
Solve All Obligations with
  intros ; destruct h ; tea; cbn; redSubst (Id A x y);
  tea; first [now eapply irrLR | eapply redtywf_refl; gtyping].

#[program]
Definition normRedIdr {Γ A x y B l} (h : [Γ ||-Id<l> B ≅ Id A x y])
  : [Γ ||-Id<l> B ≅ Id A x y] :=
  {| IdRedTy.tyR := A ; IdRedTy.lhsR := x ; IdRedTy.rhsR := y ;
     IdRedTy.tyL := h.(IdRedTy.tyL) ; IdRedTy.lhsL := h.(IdRedTy.lhsL) ; IdRedTy.rhsL := h.(IdRedTy.rhsL) ; |}.
Solve All Obligations with
  intros ; destruct h ; tea; cbn; redSubst (Id A x y);
  tea; first [now eapply irrLR | eapply redtywf_refl; gtyping].


Definition normRedId {Γ A A' x x' y y' l} (h : [Γ ||-<l> Id A x y ≅ Id A' x' y']) : [Γ ||-Id<l> Id A x y ≅ Id A' x' y'] :=
  normRedIdr (normRedIdl (invLRId h)).

End Normalization.
