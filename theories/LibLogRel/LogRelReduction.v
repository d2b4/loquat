(** Weak-head reduction of the types and terms of the logical relation of
    the systems built from LogRel-Coq that have Σ and identity types,
    generic over the terms: a reducible type or term is related to its
    weak-head normal form.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Reduction.v at commit 9ca549d, from redFwd
    to the end. Moved here from the copies of Reduction.v in MLTTSigmaId
    and MLTTSigmaId_WeakJ, with the terms made a parameter and the term
    formers found by instance resolution (LibLogRel.TermFormers).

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
    LibLogRel.LogRelTransitivityConsequences,
    LibLogRel.LogRelReductionLemmas, LibLogRel.PackedPER,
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
  LogRelTransitivityConsequences LogRelReductionLemmas PackedPER.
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

  Lemma redFwd {Γ l A B} (lr : [Γ ||-<l> A ≅ B]) :
    [Γ ||-<l> (whredtyL lr).(tyred_whnf) ≅ (whredtyR lr).(tyred_whnf)].
  Proof.
    indLR lr.
    - intros []; cbn in *; apply LRU_; econstructor; tea; eapply redtywf_refl, wft_U; gtyping.
    - intros []; cbn in *; apply LRne_; econstructor.
      1,2: eapply redtywf_refl; gtyping.
      tea.
    - intros [???? [] []] _ _; cbn in *; apply LRPi'; econstructor.
      1,2: econstructor; [eapply redtywf_refl|..]; tea; gtyping.
      all: tea.
    - intros []; cbn in *; apply LRNat_; econstructor; eapply redtywf_refl, wft_term, ty_nat; gtyping.
    - intros []; cbn in *; apply LREmpty_; econstructor; eapply redtywf_refl, wft_term, ty_empty; gtyping.
    - intros [???? [] []] _ _; cbn in *; apply LRSig'; econstructor.
      1,2: econstructor; [eapply redtywf_refl|..]; tea; gtyping.
      all: tea.
    - intros [] _; cbn in *; apply LRId'; econstructor.
      1,2: eapply redtywf_refl; gtyping.
      all: tea.
  Qed.

  Lemma redFwd' {Γ l A B} (lr : [Γ ||-<l> A ≅ B]) :
    [Γ ||-<l> A ≅ (whredtyL lr).(tyred_whnf)] × [Γ ||-<l> B ≅ (whredtyR lr).(tyred_whnf)].
  Proof.
    split.
    - eapply redSubst; [eapply lrefl, redFwd|]; gtyping.
    - eapply redSubst; [eapply urefl, redFwd|]; gtyping.
  Qed.

  Lemma redFwdURedTm {Γ l l' A B t} {h : URedTy (term := term) (U := U) l Γ A B}
    (Rt : URedTm.URedTm (term := term) (U := U) (isType := isType) l' Γ t) :
    URedTm.URedTm (term := term) (U := U) (isType := isType) l' Γ (URedTm.te Rt).
  Proof.
    destruct Rt; econstructor; cbn; tea.
    eapply redtmwf_refl, tmr_wf_r; tea.
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Lemma redFwdPiRedTm {Γ l A B t} {ΠA : [Γ ||-Π<l> A ≅ B]}
    (Rt : PiRedTm (Lam := Lam) ΠA t) : PiRedTm (Lam := Lam) ΠA (PiRedTmEq.nf Rt).
  Proof.
    destruct Rt; econstructor; cbn; tea.
    cbn in *; eapply redtmwf_refl, tmr_wf_r; tea.
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Lemma redFwdSigRedTm {Γ l A B t} {ΣA : [Γ ||-Σ<l> A ≅ B]}
    (Rt : SigRedTm (Pair := Pair) ΣA t) : SigRedTm (Pair := Pair) ΣA (SigRedTmEq.nf Rt).
  Proof.
    destruct Rt; econstructor; cbn; tea.
    cbn in *; eapply redtmwf_refl, tmr_wf_r; tea.
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Lemma redTmFwd {Γ l A B t u} {RA : [Γ ||-<l> A ≅ B]}
    (Rtu : [Γ ||-<l> t ≅ u : A | RA]) :
    [Γ ||-<l> (whredtmL Rtu).(tmred_whnf) ≅ (whredtmR Rtu).(tmred_whnf) : _  | RA].
  Proof.
    revert Rtu; caseLR RA; intros h []; cbn in *; unshelve econstructor.
    all: try match goal with
      | [|- URedTm.URedTm _ _ _] => tea ; (unshelve now eapply redFwdURedTm) ; [| | | tea]
      | [|- PiRedTm _ _] => tea ; now eapply redFwdPiRedTm
      | [|- SigRedTm _ _] => tea; now eapply redFwdSigRedTm
      | [|- [_ |-[ _ ] _ :⤳*: _ : _]] => apply redtmwf_refl ; cbn; eapply tmr_wf_r; tea end.
    all: tea.
    pose proof (Rtu := redTyRecFwd _ relEq).
    pose proof (eql := whredtm_ty_det (whredtyL Rtu) (whredtm redL)).
    pose proof (eqr := whredtm_ty_det (whredtyR Rtu) (whredtm redR)).
    cbn in eql, eqr; rewrite <-eql, <-eqr.
    eapply redTyRecBwd, redFwd.
  Qed.

  Lemma redTmFwd' {Γ l A B t u} {RA : [Γ ||-<l> A ≅ B]}
    (Rtu : [Γ ||-<l> t ≅ u : A | RA]) :
    [× [Γ ||-<l> t ≅ (whredtmL Rtu).(tmred_whnf) : _| RA],
      [Γ ||-<l> (whredtmL Rtu).(tmred_whnf) ≅ (whredtmR Rtu).(tmred_whnf) : _  | RA],
      [Γ ||-<l> (whredtmR Rtu).(tmred_whnf) ≅ u : _ | RA],
      [Γ ||-<l> A ≅ (whredtyL RA).(tyred_whnf)] &
      [Γ ||-<l> A ≅ (whredtyR RA).(tyred_whnf)] ].
  Proof.
    pose proof (redTmFwd Rtu); pose proof (redFwd' RA) as [RAwh RBwh].
    split; tea.
    + eapply redSubstLeftTmEq; [now eapply lrefl|].
      eapply redtm_conv; [|symmetry; now eapply escapeEq ].
      eapply tmred_whnf_red.
    + symmetry; eapply redSubstLeftTmEq; [now eapply urefl|].
      eapply redtm_conv; [|symmetry; now eapply escapeEq ].
      eapply tmred_whnf_red.
    + etransitivity;[|tea]; tea.
  Qed.

End Reduction.
