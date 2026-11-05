(** Validity of Π types, as types and as terms of the universe, and of
    their congruence, for the systems built from LogRel-Coq that have Σ
    and identity types, generic over the terms.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Pi.v at commit 9ca549d. Moved
    here from the copies of Validity/Introductions/Pi.v in MLTTSigmaId
    and MLTTSigmaId_WeakJ, with the terms made a parameter and the term
    formers found by instance resolution, the
    lifting of substitutions the systems' own, through
    SubstFunctionLaws; PiValidU, a headline theorem, is restated in the
    rows.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel's syntax, judgment classes and logical
    relation up to LibLogRel.LogRelNeutral, LibLogRel.LogRelWeakening,
    LibLogRel.LogRelReductionLemmas, .LogRelInstKripke,
    .LogRelNormalRed, .LogRelIntroUniverse, .LogRelIntroPoly,
    .LogRelIntroPi, .PERTacticsUF, .PERTactics, .ValidityDef,
    .ValidityInduction, .ValidityIrrelevance, .ValidityIrrelevancePER,
    .ValidityProperties, .ValidityEscape, .ValidityTactics,
    .ValidityIntroUniverse, .ValidityIntroPoly, Equations, Stdlib.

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
  LogRelIntroPi PERTacticsUF PERTactics ValidityTactics ValidityIntroUniverse
  ValidityIntroPoly.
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

Section PiValidity.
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
  Local Notation eta_up_single_subst :=
    (SubstLemmas.eta_up_single_subst subst_fun up_ren_fun up_subst_fun).

  Lemma validΠdom {Γ Γ' F F' G G' l}
    {VΓ : [||-v Γ ≅ Γ']}
    (VΠ : [Γ ||-v<l> Prod F G ≅ Prod F' G' | VΓ]) :
    [Γ ||-v<l> F ≅ F' | VΓ].
  Proof.
    constructor; intros ? wfΔ ?? Vσ.
    pose proof (RΠ := validTyExt VΠ wfΔ Vσ).
    rewrite 2!subst_prod in RΠ.
    now unshelve eapply (instKripke _ (normRedΠ RΠ).(PolyRed.shpRed)).
  Qed.

  Lemma validΠcod {Γ Γ' F F' G G' l}
    {VΓ : [||-v Γ ≅ Γ']}
    (VΠ : [Γ ||-v<l> Prod F G ≅ Prod F' G' | VΓ]) :
    [Γ,, F ||-v<l> G ≅ G' | validSnoc VΓ (validΠdom VΠ)].
  Proof.
    constructor; intros ? wfΔ ?? [Vσ hd].
    pose proof (RΠ := validTyExt VΠ wfΔ Vσ).
    rewrite 2!subst_prod in RΠ.
    generalize (instKripkeSubst (normRedΠ RΠ).(PolyRed.posRed) _ hd).
    cbn -[wk1]; now rewrite 2!eta_up_single_subst.
  Qed.

  Lemma substSΠ {Γ Γ' F F' G G' t u l}
    {VΓ : [||-v Γ ≅ Γ']}
    (VΠ : [Γ ||-v<l> Prod F G ≅ Prod F' G' | VΓ])
    (Vt : [Γ ||-v<l> t ≅ u : F | VΓ | validΠdom VΠ]) :
    [_ ||-v<l> G[t..] ≅ G'[u..] | VΓ].
  Proof. eapply substS ; tea; eapply validΠcod. Qed.

  Definition PiValid {l Γ Γ' F F' G G'} (VΓ : [||-v Γ ≅ Γ'])
    (VF : [Γ ||-v< l > F ≅ F' | VΓ ])
    (VG : [Γ ,, F ||-v< l > G ≅ G' | validSnoc VΓ VF]) :
    [Γ ||-v< l > Prod F G ≅ Prod F' G' | VΓ].
  Proof.
    constructor; intros; rewrite 2!subst_prod.
    eapply LRPi', substParamRedTy; tea; intros.
    - now eapply wft_prod.
    - now eapply convty_prod.
  Qed.

  Lemma PiValidU {Γ Γ' F F' G G'}
    (VΓ : [||-v Γ ≅ Γ'])
    (VF : [ Γ ||-v< one > F ≅ F' | VΓ ])
    (VΓF := validSnoc VΓ VF)
    (VU : [ Γ ||-v< one > U | VΓ ])
    (VU' : [ Γ ,, F ||-v< one > U | VΓF ])
    (VFU : [ Γ ||-v< one > F ≅ F' : U | VΓ | VU ])
    (VGU : [ Γ ,, F ||-v< one > G ≅ G' : U | VΓF | VU' ]) :
    [ Γ ||-v< one > Prod F G ≅ Prod F' G' : U | VΓ | UValid VΓ ].
  Proof.
    constructor; intros ? wfΔ0 ?? Vσ.
    pose proof (univValid zero VFU) as VF0.
    pose proof (univValid zero VGU) as VG0.
    pose (v := validSnoc VΓ (urefl VF)).
    assert [_ ||-v<one> G ≅ G' : _ | _ | UValid v] by irrValid.
    pose proof (Vuσ := liftSubst' VF Vσ).
    pose proof (Vuσ' := liftSubst' (urefl VF) (urefl Vσ)).
    instValid Vuσ'.
    instValid Vuσ; instValid Vσ; escape.
    unshelve econstructor.
    1,2: econstructor; [apply redtmwf_refl; rewrite subst_prod, ?U_subst; eapply ty_prod; tea| rewrite subst_prod; apply isType_Prod].
    1: rewrite <- (U_subst (BaseFormerLaws := BLaws) σ); now eassumption.
    1: rewrite <- (U_subst (BaseFormerLaws := BLaws) (up_subst_fun σ)); now eassumption.
    1: rewrite <- (U_subst (BaseFormerLaws := BLaws) σ'); now eassumption.
    1: rewrite <- (U_subst (BaseFormerLaws := BLaws) (up_subst_fun σ')); now eassumption.
    1: cbn; rewrite 2!subst_prod; eapply convtm_prod.
    1,2: rewrite <- (U_subst (BaseFormerLaws := BLaws) σ); now eassumption.
    1: rewrite <- (U_subst (BaseFormerLaws := BLaws) (up_subst_fun σ)); now eassumption.
    enough (h : [ Δ ||-< zero > (Prod F G)[σ] ≅ (Prod F' G')[σ']]) by exact (cumLR h).
    eapply validTyExt; tea; unshelve eapply PiValid; tea.
    eapply convValidTy; exact VG0.
  Qed.

End PiValidity.
