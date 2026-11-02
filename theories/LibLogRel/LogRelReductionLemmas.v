(** Closure of the logical relation of the systems built from LogRel-Coq
    that have Σ and identity types under weak-head expansion of types and
    terms, generic over the terms.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Reduction.v at commit 9ca549d, up to
    redwfSubstTmEq, but for red_redtywf_trans and red_redtmwf_trans,
    which LibLogRel.RedTypeProperties and LibLogRel.RedTermBaseProperties
    state. Moved here from the copies of ReductionLemmas.v in
    MLTTSigmaId and MLTTSigmaId_WeakJ, with the terms made a parameter and
    the term formers found by instance resolution (LibLogRel.TermFormers).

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
    LibLogRel.LogRelSymmetry, LibLogRel.LogRelTransitivityLemmas,
    LibLogRel.LogRelTransitivityLemmasSigId, LibLogRel.LogRelTransitivity,
    LibLogRel.LogRelTransitivityConsequences, LibLogRel.PackedPER,
    LibLogRel.Syntax.RenamingLaws, LibLogRel.Syntax.SubstitutionLaws,
    LibLogRel.Syntax.RawWeakening, LibLogRel.Syntax.WellWeakening,
    LibLogRel.Syntax.WeakeningSubstLemmas, LibLogRel.AutoSubst, Equations,
    Stdlib.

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
  LogRelSymmetry LogRelTransitivityLemmas
  LogRelTransitivityLemmasSigId LogRelTransitivity
  LogRelTransitivityConsequences PackedPER.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws RawWeakening
  WellWeakening WeakeningSubstLemmas.

Import UnscopedNotations.

Set Universe Polymorphism.
Set Printing Universes.
Set Printing Primitive Projection Parameters.
Set Primitive Projections.
From Equations Require Import Equations.


Section Reduction.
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
    `{!TermFormerLaws whne}.

  #[local] Existing Instance perLRTy.
  #[local] Existing Instance perLRTm.

  Lemma redSubst {Γ A B B' l} :
    [Γ ||-<l> B ≅ B'] ->
    [Γ |- A ⤳* B] ->
    [Γ ||-<l> A ≅ B'].
  Proof.
    intros lr; revert A; indLR lr.
    - intros [] **; apply LRU_.
      econstructor; tea; now eapply red_redtywf_trans.
    - intros [] **; apply LRne_.
      econstructor; tea; now eapply red_redtywf_trans.
    - intros [???? []] **; cbn in *; apply LRPi'.
      econstructor; tea; constructor; tea; now eapply red_redtywf_trans.
    - intros [] **; apply LRNat_.
      constructor; tea; now eapply red_redtywf_trans.
    - intros [] **; apply LREmpty_.
      constructor; tea; now eapply red_redtywf_trans.
    - intros [???? []] **; cbn in *; apply LRSig'.
      econstructor; tea; constructor; tea; now eapply red_redtywf_trans.
    - intros [] **; cbn in *; apply LRId'.
      econstructor; tea; now eapply red_redtywf_trans.
  Qed.

  Lemma redwfSubst {Γ A B B' l} :
    [Γ ||-<l> B ≅ B'] ->
    [Γ |- A :⤳*: B] ->
    [Γ ||-<l> A ≅ B'].
  Proof.
    intros ? []; now eapply redSubst.
  Qed.


  Lemma redURedTm {Γ l l' A B t u} {h : URedTy (term := term) (U := U) l Γ A B} :
    [Γ |- t ⤳* u : A] ->
    URedTm.URedTm (term := term) (U := U) (isType := isType) l' Γ u ->
    URedTm.URedTm (term := term) (U := U) (isType := isType) l' Γ t.
  Proof.
    intros redtu ru; pose proof (whredL_conv (LRU_ h)).
    assert [Γ |- t : U] by (eapply ty_conv; [now eapply redtm_ty_src| now escape]).
    destruct ru as [nf]; exists nf; tea.
    now eapply red_redtmwf_trans.
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Lemma redPiRedTm {Γ l A B t u} {h : [Γ ||-Π<l> A ≅ B]} :
    [Γ |- t ⤳* u : A] ->
    PiRedTm (Lam := Lam) h u ->
    PiRedTm (Lam := Lam) h t.
  Proof.
    intros redtu ru; pose proof (whredL_conv (LRPi' h)).
    destruct ru as [nf]; exists nf; tea.
    now eapply red_redtmwf_trans.
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Lemma redSigRedTm {Γ l A B t u} {h : [Γ ||-Σ<l> A ≅ B]} :
    [Γ |- t ⤳* u : A] ->
    SigRedTm (Pair := Pair) h u ->
    SigRedTm (Pair := Pair) h t.
  Proof.
    intros redtu ru; pose proof (whredL_conv (LRSig' h)).
    destruct ru as [nf]; exists nf; tea.
    now eapply red_redtmwf_trans.
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Lemma redSubstLeftTmEq {Γ A B t u v l} (RA : [Γ ||-<l> A ≅ B]) :
    [Γ ||-<l> u ≅ v : A | RA] ->
    [Γ |- t ⤳* u : A ] ->
    [Γ ||-<l> t ≅ v : A | RA].
  Proof.
    intros Ruv redtu.
    pose proof (conv:= whredL_conv RA).
    revert t u v Ruv conv redtu ; indLR RA.
    - intros * [] **; unshelve econstructor; tea.
      1: (unshelve now eapply redURedTm); [| |tea].
      1: tea.
      assert (redtytu : [Γ |-[ ta ] t ⤳* u]) by (eapply redty_term; cbn in *; now eapply redtm_conv).
      eapply redTyRecBwd, redSubst; tea; now eapply redTyRecFwd.
    - intros * [] **; econstructor; tea.
      now eapply red_redtmwf_trans.
    - intros * ?? * [] **; unshelve econstructor; tea.
      1: now eapply redPiRedTm.
      all: cbn; eauto.
    - intros * [] **; econstructor; tea.
      now eapply red_redtmwf_trans.
    - intros * [] **; econstructor; tea.
      now eapply red_redtmwf_trans.
    - intros * ?? * [] **; unshelve econstructor; tea.
      1: now eapply redSigRedTm.
      all: cbn; eauto.
    - intros * ? * [] **; unshelve econstructor.
      4: tea.
      2: now eapply red_redtmwf_trans.
      all: cbn; eauto.
  Qed.



  Lemma redSubstTmEq {Γ A A' tl tr ul ur l} (RA : [Γ ||-<l> A ≅ A']) :
    [Γ ||-<l> ul ≅ ur : A | RA] ->
    [Γ |- tl ⤳* ul : A ] ->
    [Γ |- tr ⤳* ur : A' ] ->
    [Γ ||-<l> tl ≅ tr : A | RA].
  Proof.
    intros.
    assert [Γ |- tr ⤳* ur : A ].
    1: eapply redtm_conv; tea; escape; now symmetry.
    eapply redSubstLeftTmEq; tea; symmetry.
    eapply redSubstLeftTmEq; tea; now symmetry.
  Qed.

  Lemma redSubstTmEq' {Γ A A' tl tr ul ur l} (RA : [Γ ||-<l> A ≅ A']) :
    [Γ ||-<l> ul ≅ ur : A | RA] ->
    [Γ |- tl ⤳* ul : A ] ->
    [Γ |- tr ⤳* ur : A' ] ->
    [Γ ||-<l> tl ≅ tr : A | RA] × [Γ ||-<l> tl ≅ ul : _ | lrefl RA] × [Γ ||-<l> tr ≅ ur : _ | urefl RA].
  Proof.
    intros; split; [|split].
    + now eapply redSubstTmEq.
    + eapply redSubstLeftTmEq; tea; now eapply lrefl, irrLR.
    + eapply redSubstLeftTmEq; tea; now eapply urefl, irrLRConv.
  Qed.

  Lemma redwfSubstTmEq {Γ A t u v l} (RA : [Γ ||-<l> A]) :
    [Γ ||-<l> u ≅ v : A | RA] ->
    [Γ |- t :⤳*: u : A ] ->
    [Γ ||-<l> t ≅ v : A | RA].
  Proof.
    intros ? []; now eapply redSubstLeftTmEq.
  Qed.

End Reduction.
