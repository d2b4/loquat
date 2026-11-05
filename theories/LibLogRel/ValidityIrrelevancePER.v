(** Validity as partial equivalence relations, for the systems built
    from LogRel-Coq that have Σ and identity types, generic over the
    terms: the instances for valid contexts, substitutions, types and
    terms, and the irrelevance, symmetry and transitivity of valid
    terms.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Irrelevance.v at commit 9ca549d, from perValid to
    the end. Moved here from the copies of Validity/IrrelevancePER.v in
    MLTTSigmaId and MLTTSigmaId_WeakJ, with the terms made a parameter,
    the term formers found by instance resolution, and the partial
    equivalences of the logical relation declared locally; the
    instances are local here, and each system declares its own; in
    irrelevanceSubstEqExt the extensionality of substitution is the law
    subst_ext, where the rows rewrote with their AutoSubst instances;
    transValidTm, a headline theorem, is restated in the rows.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel.Utils, LibLogRel.Tactics, LibLogRel.TermFormers,
    LibLogRel.TermFormerLaws, LibLogRel.JudgmentNotations,
    LibLogRel.GenericJudgments, LibLogRel.GenericProperties, the property
    classes of LibLogRel.TypingBaseProperties,
    LibLogRel.ConvTypeBaseProperties, LibLogRel.ConvTermBaseProperties,
    LibLogRel.ConvNeuBaseProperties, LibLogRel.RedTypeProperties,
    LibLogRel.RedTermBaseProperties, LibLogRel.SigIdTypingProperties,
    LibLogRel.SigIdConvTermProperties and LibLogRel.SigIdRedTermProperties,
    LibLogRel.SigIdGenericConsequences, LibLogRel.GenericDeterminism,
    LibLogRel.NotationsLogRel, LibLogRel.LogRelPrelude, .LogRelUniverse,
    .LogRelNe, .LogRelPoly, .LogRelPi, .LogRelNat, .LogRelEmpty, .LogRelSig,
    .LogRelId, .LogRelDef, .LogRelHelper, .LogRelHelperId, .LogRelInduction,
    LibLogRel.LogRelWhRedTy, LibLogRel.LogRelWhRedTyHelper,
    LibLogRel.LogRelWhRedTm, LibLogRel.LogRelWhRedTmHelper,
    LibLogRel.LogRelEscape, LibLogRel.LogRelInversion, LibLogRel.LogRelFold,
    LibLogRel.LogRelIrrelevanceSigId, LibLogRel.LogRelIrrelevance,
    LibLogRel.LogRelSymmetryLemmas, LibLogRel.LogRelSymmetry,
    LibLogRel.LogRelTransitivityLemmas,
    LibLogRel.LogRelTransitivityLemmasSigId, LibLogRel.LogRelTransitivity,
    LibLogRel.PackedPER, LibLogRel.LogRelTransitivityConsequences,
    LibLogRel.ValidityDef, LibLogRel.ValidityInduction,
    LibLogRel.ValidityIrrelevance, LibLogRel.Syntax.RenamingLaws,
    LibLogRel.Syntax.SubstitutionLaws, LibLogRel.Syntax.RawWeakening,
    LibLogRel.Syntax.WellWeakening, LibLogRel.Syntax.WeakeningSubstLemmas,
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
  SigIdConvTermProperties SigIdRedTermProperties SigIdGenericConsequences
  GenericDeterminism NotationsLogRel LogRelPrelude LogRelUniverse LogRelNe
  LogRelPoly LogRelPi LogRelNat LogRelEmpty LogRelSig LogRelId LogRelDef
  LogRelHelper LogRelHelperId LogRelInduction LogRelWhRedTy
  LogRelWhRedTyHelper LogRelWhRedTm LogRelWhRedTmHelper LogRelEscape
  LogRelInversion LogRelFold LogRelIrrelevanceSigId LogRelIrrelevance
  LogRelSymmetryLemmas LogRelSymmetry LogRelTransitivityLemmas
  LogRelTransitivityLemmasSigId LogRelTransitivity PackedPER
  LogRelTransitivityConsequences ValidityDef ValidityInduction ValidityIrrelevance.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws RawWeakening
  WellWeakening WeakeningSubstLemmas.

From Equations Require Import Equations.

Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section IrrelevancePER.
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
    `{!TypingProperties (term := term) (elimSuccHypTy := elimSuccHypTy)
      (ta := ta)}
    `{!TypingUnivProperties (term := term) (U := U) (ta := ta)}
    `{!ConvTermProperties (term := term) (isPosType := isPosType) (ta := ta)}
    `{!ConvTermUnivProperties (term := term) (U := U) (ta := ta)}
    `{!RedTermProperties (term := term) (elimSuccHypTy := elimSuccHypTy)
      (ta := ta)}
    `{!TypeHeadLaws isType whne}
    `{!TermFormerLaws whne}
    {EqDecT : EqDec term}.

  #[local] Existing Instance perLRTy.
  #[local] Existing Instance perLRTm.


#[local] Instance perValid : PER (VAdequate VR).
Proof.
  constructor; red; intros; [now apply symValid|now eapply transValid].
Qed.

#[local] Instance perSubst {Γ Γ'} (VΓ : [||-v Γ ≅ Γ']) {Δ} (wfΔ : [|- Δ]) : PER (VΓ.(VPack.eqSubst) _ wfΔ).
Proof.
  constructor; red; intros.
  - unshelve now eapply symSubst, convSubst, convSubst'.
    all: first [now symmetry| now eapply urefl].
  - unshelve now eapply transSubst; tea; eapply convSubst'.
    now eapply urefl.
Qed.

#[local] Instance perValidTy {Γ Γ' l} (VΓ : [||-v Γ ≅ Γ']) : PER (typeValidity _ _ VΓ l).
Proof.
  constructor; red; intros.
  - unshelve now eapply symValidTy, convValidTy, convValidTy'.
    all: first [now symmetry| now eapply urefl].
  - unshelve now eapply transValidTy; tea; eapply convValidTy'.
    now eapply urefl.
Qed.

#[local] Instance iperValidTy l : IPER (VAdequate VR) (fun _ => term) (fun _ _ VΓ => typeValidity _ _ VΓ l).
Proof.
  constructor.
  - intros; now eapply symValidTy.
  - intros; now eapply transValidTy.
Defined. (* data: a witness in Type; matches and projections on it reduce *)

Lemma irrSubst {Γ0 Γ0' Γ1 Γ1'} {VΓ0 : [||-v Γ0 ≅ Γ0']} {VΓ1 : [||-v Γ1 ≅ Γ1']} :
  [||-v Γ0 ≅ Γ1] ->
  forall {Δ} (wfΔ : [|- Δ]) {σ σ'},
  [Δ ||-v σ ≅ σ' : _ | VΓ0 | wfΔ ] ->
  [Δ ||-v σ ≅ σ' : _ | VΓ1 | wfΔ ].
Proof.
  intros; unshelve now eapply convSubst', convSubst.
  now etransitivity.
Qed.

Lemma irrValidTy  {Γ0 Γ0' Γ1 Γ1' l A B}
  {VΓ0 : [||-v Γ0 ≅ Γ0']}
  {VΓ1 : [||-v Γ1 ≅ Γ1']}
  : [||-v Γ0 ≅ Γ1] -> [Γ0 ||-v<l> A ≅ B | VΓ0] -> [Γ1 ||-v<l> A ≅ B | VΓ1].
Proof.
  intros; unshelve now eapply convValidTy, convValidTy'.
  etransitivity; [|tea]; now symmetry.
Qed.

Lemma irrValidTyRfl {Γ Γ' l A B}
  {VΓ VΓ' : [||-v Γ ≅ Γ']}
  : [Γ ||-v<l> A ≅ B | VΓ] -> [Γ ||-v<l> A ≅ B | VΓ'].
Proof.
  eapply irrValidTy; now eapply lrefl.
Qed.

Lemma symValidTy' {Γ Γ' l A B} {VΓ : [||-v Γ ≅ Γ']} :
  [_ ||-v<l> A ≅ B | VΓ] -> [_ ||-v<l> B ≅ A | symValid VΓ].
Proof. eapply symValidTy. Qed.



(* Still useful ?*)
Lemma irrelevanceLift {l A F G Γ} (VΓ : [||-v Γ])
  (VFG : [Γ ||-v<l> F ≅ G | VΓ]) :
  [Γ ,, F ||-v<l> A | validSnoc VΓ VFG] ->
  [Γ ,, G ||-v<l> A | validSnoc VΓ (symmetry VFG)].
Proof.
  intros; eapply irrValidTy; tea; now eapply validSnoc.
Qed.

Lemma irrValidTm {Γ0 Γ0' Γ1 Γ1' l l0 l1 A0 A0' A1 A1' t u}
  {VΓ0 : [||-v Γ0 ≅ Γ0']}
  {VΓ1 : [||-v Γ1 ≅ Γ1']}
  (VΓ01 : [||-v Γ0 ≅ Γ1])
  (VA0 : [_ ||-v<l0> A0 ≅ A0' | VΓ0])
  (VA1 : [_ ||-v<l1> A1 ≅ A1' | VΓ1]) :
  [_ ||-v<l> A0 ≅ A1 | VΓ01] ->
  [_ ||-v<l0> t ≅ u : _ | _ | VA0] ->
  [_ ||-v<l1> t ≅ u :  _ | _ | VA1].
Proof.
  intros VA Vt; constructor; intros.
  assert [VΓ0 | _ ||-v σ ≅ σ' : _ | wfΔ]
  by (eapply irrSubst; tea; now symmetry).
  eapply irrLRCum.
  2: now unshelve now eapply validTmExt.
  eapply validTyExt; tea.
  now eapply lrefl, convSubst.
Qed.

Lemma irrValidTmRfl {Γ Γ' l A A' B B' t u}
  {VΓ VΓ' : [||-v Γ ≅ Γ']}
  {VA : [Γ ||-v<l> A ≅ B | VΓ]}
  {VA' : [Γ ||-v<l> A' ≅ B' | VΓ']} :
  A = A' ->
  [_ ||-v<l> t ≅ u : _ | _ | VA] -> [_ ||-v<l> t ≅ u : _ | _ | VA'].
Proof.
  intros ?; subst.
  unshelve now eapply irrValidTm; eapply convValidTy; eapply lrefl.
  now eapply lrefl.
Qed.


#[local] Instance perValidTm {Γ Γ' l A A'} (VΓ : [||-v Γ ≅ Γ']) (VA : [_ ||-v<l> A ≅ A' | VΓ]) :
  PER (termEqValidity _ _ _ _ _ VΓ VA).
Proof.
  constructor; red; intros; constructor; intros.
  - eapply symLR, irrLRConv.
    2: (unshelve now eapply validTmExt) ; tea; now symmetry.
    eapply validTyExt; tea; now eapply urefl.
  - unshelve now etransitivity; eapply irrLR; eapply validTmExt.
    all: first [eassumption | now eapply lrefl].
Qed.

Lemma symValidTm {Γ Γ' l A A' t t'}
  {VΓ : [||-v Γ ≅ Γ']} (VΓ' : [||-v Γ' ≅ Γ])
  {VA : [Γ ||-v<l> A ≅ A' | VΓ]} (VA' : [_ ||-v<l> A' ≅ A | VΓ']) :
  [_ ||-v<l> t ≅ t' : _ | _ | VA] -> [_ ||-v<l> t' ≅ t : _ | _ | VA'].
Proof. intros; symmetry; now eapply irrValidTm. Qed.

Lemma symValidTm' {Γ Γ' l A A' t t'}
  {VΓ : [||-v Γ ≅ Γ']} {VA : [_ ||-v<l> A ≅ A' | VΓ]} :
  [_ ||-v<l> t ≅ t' : _ | _ | VA] -> [_ ||-v<l> t' ≅ t : _ | _ | symValidTy' VA ].
Proof. now apply symValidTm. Qed.

Lemma transValidTm {Γ Γ' Γ'' l A A' A'' t t' t''}
  {VΓ : [||-v Γ ≅ Γ']} (VΓ' : [||-v Γ' ≅ Γ'']) (VΓ'' : [||-v Γ ≅ Γ''])
  {VA : [Γ ||-v<l> A ≅ A' | VΓ]} (VA' : [_ ||-v<l> A' ≅ A'' | VΓ']) (VA'' : [_ ||-v<l> A ≅ A'' | VΓ'']) :
  [_ ||-v<l> t ≅ t' : _ | _ | VA] ->
  [_ ||-v<l> t' ≅ t'' : _ | _ | VA'] ->
  [_ ||-v<l> t ≅ t'' : _ | _ | VA''].
Proof.
  intros; etransitivity; eapply irrValidTm.
  2,4: tea.
  1: eapply irrValidTy, lrefl; tea; now eapply lrefl.
  symmetry; eapply irrValidTy; tea.
  Unshelve. 1: now eapply lrefl. now symmetry.
Qed.


Lemma irrelevanceSubstEqExt {Γ Γ'} (VΓ : [||-v Γ ≅ Γ']) {σ1 σ1' σ2 σ2' Δ}
  (wfΔ : [|- Δ]) (eq1 : σ1 =1 σ1') (eq2 : σ2 =1 σ2') :
  [Δ ||-v σ1 ≅ σ2 : Γ | VΓ | wfΔ ] ->
  [Δ ||-v σ1' ≅ σ2' : Γ | VΓ | wfΔ ].
Proof.
  revert Δ wfΔ σ1 σ1' σ2 σ2' eq1 eq2; indValid VΓ.
  - constructor.
  - intros ??????? ih ?????? eq1 eq2 [tl hd].
    unshelve eexists (ih _ _ _ _ _ _ _ _ tl).
    1,2: red; intros; eauto.
    rewrite <- (eq1 var_zero); rewrite <- (eq2 var_zero).
    eapply irrLREq; tea; apply subst_ext; intros n; apply eq1.
Qed.

End IrrelevancePER.
