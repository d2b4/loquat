(** Reflection for the logical relation of the systems built from
    LogRel-Coq that have Σ and identity types, generic over the terms:
    well-typed neutral terms related by neutral conversion are reducibly
    equal at every reducible type, and in particular so is the last
    variable.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Neutral.v at commit 9ca549d, from
    reflect_Nat to the end; the lemmas before it are in
    LibLogRel.LogRelNeutralLemmas, which this file re-exports. Moved
    here from the copies of LogicalRelation/Neutral.v in MLTTSigmaId
    and MLTTSigmaId_WeakJ, with the terms made a parameter and the term
    formers found by instance resolution (LibLogRel.TermFormers).

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel.LogRelNeutralLemmas, LibLogRel.Utils, LibLogRel.Tactics, LibLogRel.TermFormers,
    LibLogRel.TermFormerLaws, LibLogRel.JudgmentNotations,
    LibLogRel.GenericJudgments, LibLogRel.GenericProperties, the property
    classes of LibLogRel.TypingBaseProperties,
    LibLogRel.ConvTypeBaseProperties, LibLogRel.ConvTermBaseProperties,
    LibLogRel.ConvNeuBaseProperties, LibLogRel.RedTypeProperties,
    LibLogRel.RedTermBaseProperties, LibLogRel.SigIdTypeProperties,
    LibLogRel.SigIdTypingProperties, LibLogRel.SigIdConvTermProperties,
    LibLogRel.SigIdConvNeuProperties and LibLogRel.SigIdRedTermProperties,
    LibLogRel.SigIdGenericConsequences, LibLogRel.SigIdGenericDerived,
    LibLogRel.SigIdGenericEta, LibLogRel.GenericDeterminism,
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
    LibLogRel.Syntax.RenamingLaws, LibLogRel.Syntax.SubstitutionLaws,
    LibLogRel.Syntax.RawWeakening, LibLogRel.Syntax.ContextAccess,
    LibLogRel.Syntax.WellWeakening,
    LibLogRel.Syntax.WellWeakeningLemmas,
    LibLogRel.Syntax.WeakeningSubstLemmas, LibLogRel.Syntax.PiLaws,
    LibLogRel.Syntax.SigIdLaws, LibLogRel.AutoSubst, Equations, Stdlib.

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
  SigIdGenericEta GenericDeterminism NotationsLogRel LogRelPrelude LogRelUniverse LogRelNe
  LogRelPoly LogRelPi LogRelNat LogRelEmpty LogRelSig LogRelId LogRelDef
  LogRelHelper LogRelHelperId LogRelInduction LogRelWhRedTy
  LogRelWhRedTyHelper LogRelWhRedTm LogRelWhRedTmHelper LogRelEscape
  LogRelInversion LogRelFold LogRelIrrelevanceSigId LogRelIrrelevance
  LogRelSymmetry LogRelTransitivityLemmas
  LogRelTransitivityLemmasSigId LogRelTransitivity
  LogRelTransitivityConsequences PackedPER.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws RawWeakening
  ContextAccess WellWeakening WellWeakeningLemmas WeakeningSubstLemmas PiLaws
  SigIdLaws.

From Loquat.LibLogRel Require Export LogRelNeutralLemmas.

Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Set Universe Polymorphism.
Set Printing Universes.
Set Printing Primitive Projection Parameters.
Set Primitive Projections.
From Equations Require Import Equations.

Section Neutral.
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
      (Snd := Snd) (Id := Id) (Refl := Refl) (IdElim := IdElim)}.

  #[local] Existing Instance perLRTy.
  #[local] Existing Instance perLRTm.

  Lemma reflect_Nat {l Γ A B} (NA : NatRedTy.NatRedTy (term := term) (Nat := Nat) Γ A B) : reflect (LRNat_ l NA).
  Proof.
    red; intros; pose proof (whredL_conv (LRNat_ l NA)).
    assert [Γ |- n : Nat] by now eapply ty_conv.
    econstructor.
    1,2: eapply redtmwf_refl; tea; now eapply ty_conv.
    2: do 2 constructor; tea.
    1: eapply convtm_convneu ; [exact isPosType_Nat|..].
    1,3: eapply convneu_conv; [|eassumption]; tea.
    eapply ty_conv; eassumption.
  Qed.

  Lemma reflect_Empty {l Γ A B} (NA : EmptyRedTy.EmptyRedTy (term := term) (Empty := Empty) Γ A B) : reflect (LREmpty_ l NA).
  Proof.
    red; intros; pose proof (whredL_conv (LREmpty_ l NA)).
    assert [Γ |- n : Empty] by now eapply ty_conv.
    assert [Γ |- n' : Empty] by now eapply ty_conv.
    econstructor.
    1,2: eapply redtmwf_refl; tea; now eapply ty_conv.
    constructor; tea; now eapply convneu_conv.
  Qed.

  Lemma reflect_Id {l Γ A B} (IA : [Γ ||-Id<l> A ≅ B]) :
    reflect (LRId' IA).
  Proof.
    red; intros; pose proof (whredL_conv (LRId' IA)).
    assert [Γ |- n : IdRedTyPack.outTy (IdRedTy.toPack IA)] by now eapply ty_conv.
    assert [Γ |- n' : IdRedTyPack.outTy (IdRedTy.toPack IA)] by now eapply ty_conv.
    econstructor.
    1,2: eapply redtmwf_refl; tea; now eapply ty_conv.
    2: do 2 constructor; tea.
    1: eapply convtm_convneu ; [exact isPosType_Id|..].
    all: now eapply convneu_conv.
  Qed.

  Lemma reflectLR {l Γ A B} (RA : [Γ ||-<l> A ≅ B]) : reflect RA.
  Proof.
    indLR RA; intros.
    - now apply reflect_U.
    - now apply reflect_ne.
    - now apply reflect_Pi.
    - now apply reflect_Nat.
    - now apply reflect_Empty.
    - now apply reflect_Sig.
    - now apply reflect_Id.
  Qed.

  Definition neuTerm {l Γ A B} (RA : [Γ ||-<l> A ≅ B]) {n} :=
    reflect_diag RA (reflectLR RA) n.

  Lemma neNfTermEq {Γ l A n n'} (RA : [Γ ||-<l> A]) : NeNf.RedTmEq (term := term) Γ A n n' -> [RA | Γ ||- n ≅ n' : A].
  Proof. intros []; now eapply reflectLR. Qed.


  Lemma var0conv {l Γ A A' B'} (RA : [Γ ,, A ||-<l> A' ≅ B']) :
    [Γ,, A |- A⟨↑⟩ ≅ A'] ->
    [Γ |- A] ->
    [Γ ,, A ||-<l> Rel 0 : A' | RA].
  Proof.
    apply reflect_var0 ; now eapply reflectLR.
  Qed.

  Lemma var0 {l Γ A A' B'} (RA : [Γ ,, A ||-<l> A' ≅ B']) :
    A⟨↑⟩ = A' ->
    [Γ |- A] ->
    [Γ ,, A ||-<l> Rel 0 : A' | RA].
  Proof.
    intros; subst; apply var0conv; tea.
    eapply lrefl; now escape.
  Qed.

End Neutral.
