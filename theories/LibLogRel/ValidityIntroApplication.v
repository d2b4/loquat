(** Validity of application, for the systems built from LogRel-Coq
    that have Σ and identity types, generic over the terms.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Application.v at commit 9ca549d. Moved
    here from the copies of Validity/Introductions/Application.v in MLTTSigmaId
    and MLTTSigmaId_WeakJ, with the terms made a parameter and the term
    formers found by instance resolution, the
    substitution functions the systems' own, through SubstFunctionLaws;
    appValid, a headline theorem, is restated in the rows.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel's syntax, judgment classes and logical
    relation up to LibLogRel.LogRelNeutral, LibLogRel.LogRelWeakening,
    LibLogRel.LogRelReductionLemmas, .LogRelInstKripke,
    .LogRelNormalRed, .LogRelIntroUniverse, .LogRelIntroPoly,
    .LogRelIntroPi, .LogRelIntroApplication, .PERTacticsUF, .PERTactics, .ValidityDef,
    .ValidityInduction, .ValidityIrrelevance, .ValidityIrrelevancePER,
    .ValidityProperties, .ValidityEscape, .ValidityTactics,
    .ValidityIntroUniverse, .ValidityIntroPoly, .ValidityIntroPi, Equations, Stdlib.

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
  SigIdConvTermProperties SigIdConvNeuProperties SigIdRedTermProperties
  SigIdTypeProperties SigIdGenericConsequences SigIdGenericDerived
  SigIdGenericEta GenericDeterminism NotationsLogRel LogRelPrelude
  LogRelUniverse LogRelNe LogRelPoly LogRelPi LogRelNat LogRelEmpty LogRelSig
  LogRelId LogRelDef LogRelHelper LogRelHelperId LogRelInduction
  LogRelWhRedTy LogRelWhRedTyHelper LogRelWhRedTm LogRelWhRedTmHelper
  LogRelEscape LogRelInversion LogRelFold LogRelIrrelevanceSigId
  LogRelIrrelevance LogRelSymmetry LogRelTransitivityLemmas
  LogRelTransitivityLemmasSigId LogRelTransitivity
  LogRelTransitivityConsequences PackedPER LogRelNeutral LogRelWeakening
  LogRelReductionLemmas
  WhRenLaws ValidityDef ValidityInduction ValidityIrrelevance
  ValidityIrrelevancePER ValidityProperties ValidityEscape
  LogRelInstKripke LogRelNormalRed LogRelIntroUniverse LogRelIntroPoly
  LogRelIntroPi LogRelIntroApplication PERTacticsUF PERTactics ValidityTactics
  ValidityIntroUniverse ValidityIntroPoly ValidityIntroPi.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws
  RawWeakening ContextAccess WellWeakening WellWeakeningLemmas
  WeakeningSubstLemmas PiLaws SigIdLaws BaseFormerLaws.
From Loquat.LibLogRel.Syntax Require SubstLemmas.
From Equations Require Import Equations.

Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section Application.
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
    `{!ConvNeuProperties (term := term) (elimSuccHypTy := elimSuccHypTy)
      (ta := ta)}
    `{!TypeHeadLaws isType whne}
    `{!TermFormerLaws whne}
    {PLaws : PiLaws (Rel := Rel) (Prod := Prod) (Lam := Lam) (App := App)}
    {SILaws : SigIdLaws (Rel := Rel) (Sig := Sig) (Pair := Pair) (Fst := Fst)
      (Snd := Snd) (Id := Id) (Refl := Refl) (IdElim := IdElim)}
    {BLaws : BaseFormerLaws (U := U) (Nat := Nat) (Zero := Zero) (Succ := Succ)
      (Empty := Empty)}
    `{!WhRenLaws isType isPosType whnf whne}
    {subst_fun : (nat -> term) -> term -> term}
    {up_ren_fun : (nat -> nat) -> nat -> nat}
    {up_subst_fun : (nat -> term) -> nat -> term}
    {FLaws : SubstFunctionLaws term subst_fun up_ren_fun up_subst_fun}
    {EqDecT : EqDec term}.


  #[local] Existing Instance perLRTy.
  #[local] Existing Instance perLRTm.
  #[local] Existing Instance ValidityIrrelevancePER.perValid.
  #[local] Existing Instance ValidityIrrelevancePER.perSubst.
  #[local] Existing Instance ValidityIrrelevancePER.perValidTy.
  #[local] Existing Instance ValidityIrrelevancePER.iperValidTy.
  #[local] Existing Instance ValidityIrrelevancePER.perValidTm.
  #[local] Existing Instance ValidityTactics.packed_valid_tyPER.
  #[local] Existing Instance ValidityTactics.iperValidTm.
  #[local] Existing Instance ValidityTactics.packed_valid_tmPER.

  (** The substitution lemmas of LibLogRel.Syntax at the systems'
      functions, so that rewriting finds them. *)
  Local Notation subst_prod :=
    (PiLaws.subst_prod subst_fun up_ren_fun up_subst_fun).
  Local Notation singleSubstComm' :=
    (SubstLemmas.singleSubstComm' subst_fun up_ren_fun up_subst_fun).

Lemma appcongValid {Γ Γ' F F' G G' t u a b l}
  {VΓ : [||-v Γ ≅ Γ']}
  {VΠFG : [Γ ||-v<l> Prod F G ≅ Prod F' G' | VΓ]}
  (Vtu : [Γ ||-v<l> t ≅ u : Prod F G | VΓ | VΠFG])
  (Vab : [Γ ||-v<l> a ≅ b : F | VΓ | _])
  (VGa := substSΠ VΠFG Vab) :
  [Γ ||-v<l> App t a ≅ App u b : G[a..] | VΓ | VGa].
Proof.
  constructor; intros; instValid Vσσ'.
  pose proof RVΠFG as RΠ; rewrite 2!subst_prod in RΠ.
  pose proof (irrLREq _ RΠ (subst_prod _ _ _) RVtu) as RVtu'.
  cbn; rewrite 2!App_subst.
  unshelve eapply irrLREq; cycle -1.
  1: eapply (appcongTerm RΠ RVtu' RVab).
  all: refold; now rewrite <-!singleSubstComm'.
Qed.

Lemma appcongValid' {Γ Γ' F F' G G' C C' t u a b l}
  {VΓ : [||-v Γ ≅ Γ']}
  {VΠFG : [Γ ||-v<l> Prod F G ≅ Prod F' G' | VΓ]}
  (Vtu : [Γ ||-v<l> t ≅ u : Prod F G | VΓ | VΠFG])
  (Vab : [Γ ||-v<l> a ≅ b : F | VΓ | validΠdom VΠFG])
  (VC : [Γ ||-v<l> C ≅ C' | VΓ])
  (eqC : C = G[a..]):
  [Γ ||-v<l> App t a ≅ App u b : C | VΓ | VC].
Proof.
  eapply irrValidTm, appcongValid; tea.
  rewrite <-eqC; irrValid.
  Unshelve. all: irrValid.
Qed.

Lemma appValid {Γ F G t u l}
  {VΓ : [||-v Γ]}
  (* {VF : [Γ ||-v<l> F | VΓ]} *)
  {VΠFG : [Γ ||-v<l> Prod F G | VΓ]}
  (Vt : [Γ ||-v<l> t : Prod F G | VΓ | VΠFG])
  (Vu : [Γ ||-v<l> u : F | VΓ | _])
  (VGu := substSΠ VΠFG Vu) :
  [Γ ||-v<l> App t u : G[u..] | VΓ | VGu].
Proof.
  eapply lrefl, appcongValid; tea.
Qed.

End Application.
