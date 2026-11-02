(** Escape for the logical relation of the systems built from
    LogRel-Coq that have Σ and identity types, generic over the terms:
    reducible types and terms are well typed, and reducibly equal ones
    are convertible. Each system's LogicalRelation/Escape.v re-exports
    this file and keeps escapeTm, a headline theorem, proved by the
    lemma of the same name here.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), files
    theories/LogicalRelation/Escape.v and the instances whredTyLR and
    whredTmLR and the lemma whredL_conv of
    theories/LogicalRelation/Induction.v at commit 9ca549d. Moved here
    from the copies of Escape.v and Inversion.v in MLTTSigmaId and
    MLTTSigmaId_WeakJ, with the terms made a parameter, the term formers
    found by instance resolution (LibLogRel.TermFormers), the
    normal-form constructors replaced by the fields of WhTypeLaws, and
    escapeTy and escapeTm proved from the access to weak-head normal
    forms of the whole relation rather than case by case.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel.Utils, LibLogRel.Tactics, LibLogRel.TermFormers,
    LibLogRel.JudgmentNotations, LibLogRel.GenericJudgments,
    LibLogRel.GenericProperties, the property classes of
    LibLogRel.TypingBaseProperties, LibLogRel.ConvTypeBaseProperties,
    LibLogRel.ConvTermBaseProperties, LibLogRel.ConvNeuBaseProperties,
    LibLogRel.RedTypeProperties, LibLogRel.RedTermBaseProperties,
    LibLogRel.SigIdTypingProperties, LibLogRel.SigIdConvTermProperties and
    LibLogRel.SigIdRedTermProperties, LibLogRel.SigIdGenericConsequences,
    LibLogRel.GenericDeterminism, LibLogRel.NotationsLogRel,
    LibLogRel.LogRelPrelude, .LogRelUniverse, .LogRelNe, .LogRelPoly,
    .LogRelPi, .LogRelNat, .LogRelEmpty, .LogRelSig, .LogRelId, .LogRelDef,
    .LogRelHelper, .LogRelHelperId, .LogRelInduction,
    LibLogRel.LogRelWhRedTy, LibLogRel.LogRelWhRedTyHelper,
    LibLogRel.LogRelWhRedTm, LibLogRel.LogRelWhRedTmHelper,
    LibLogRel.Syntax.RenamingLaws, LibLogRel.AutoSubst, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.LibLogRel Require Import Utils Tactics TermFormers JudgmentNotations
  GenericJudgments GenericProperties TypingBaseProperties
  ConvTypeBaseProperties ConvTermBaseProperties ConvNeuBaseProperties
  RedTypeProperties RedTermBaseProperties SigIdTypingProperties
  SigIdConvTermProperties SigIdRedTermProperties SigIdGenericConsequences
  GenericDeterminism NotationsLogRel LogRelPrelude LogRelUniverse LogRelNe
  LogRelPoly LogRelPi LogRelNat LogRelEmpty LogRelSig LogRelId LogRelDef
  LogRelHelper LogRelHelperId LogRelInduction LogRelWhRedTy
  LogRelWhRedTyHelper LogRelWhRedTm LogRelWhRedTmHelper.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws.

Set Universe Polymorphism.

Section Escapes.

  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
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
      (ta := ta)}.

  (** *** Access to weak-head normal forms of the whole relation *)

  Definition whredTyLR {Γ l} :
    WhRedTyRel (isType := isType) Γ (LRAdequate Γ (LogRel l)).
  Proof.
    unshelve econstructor; intros ?? lr; caseLR lr;
      try first [now eapply whredtyL | now eapply whredtyR | now eapply whredty_conv].
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  #[local] Hint Extern 0 (WhRedTyRel _ (LRAdequate _ (LogRel _))) =>
    notypeclasses refine whredTyLR : typeclass_instances.

  Definition whredTmLR {Γ A B l} (RAB : [Γ ||-<l> A ≅ B]) :
    WhRedTmRel (whnf := whnf) Γ (whredtyL RAB).(tyred_whnf) (RAB.(LRPack.eqTm)).
  Proof.
    caseLR RAB; intros; typeclasses eauto.
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Lemma whredL_conv {Γ l A B} (lr : [Γ ||-<l> A ≅ B]) :
    [Γ |- A ≅ (whredtyL lr).(tyred_whnf)].
  Proof.
    pose proof (whredty_conv lr) as conv.
    destruct (whredtyL lr) as [? redL]; cbn in *.
    eapply convty_exp; [eapply redL | eapply redty_refl, tyr_wf_r, redL |].
    now eapply lrefl.
  Qed.

  (** *** Escape *)

  Lemma escapeTy {l Γ A B} (lr : [Γ ||-< l > A ≅ B]) :
      [Γ |- A] × [Γ |- B] × [Γ |- A ≅ B].
  Proof.
    pose proof (whredty_conv lr) as conv.
    destruct (whredtyL lr) as [? redL], (whredtyR lr) as [? redR]; cbn in *.
    prod_splitter; [now eapply tyr_wf_l | now eapply tyr_wf_l |].
    eapply convty_exp; [eapply redL | eapply redR | exact conv].
  Qed.

  Lemma escape {l Γ A B} :
      [Γ ||-< l > A ≅ B] ->
      [Γ |- A].
  Proof.
    apply escapeTy.
  Qed.

  Lemma escapeEq {l Γ A B} (lr : [Γ ||-< l > A ≅ B]) :
      [Γ |- A ≅ B].
  Proof.
    now eapply escapeTy.
  Qed.

  Lemma escapeTm {l Γ A B t u} (lr : [Γ ||-< l > A ≅ B]) :
    [Γ ||-< l > t ≅ u : A | lr ] ->
    [Γ |- t : A] × [Γ |- u : A] × [Γ |- t ≅ u : A].
  Proof.
    intros h.
    pose proof (whredL_conv lr) as convA.
    destruct (whredTmLR lr) as [wL wR wc]; cbn in *.
    prod_splitter.
    - eapply ty_conv; [eapply tmr_wf_l, (wL _ _ h) | now symmetry].
    - eapply ty_conv; [eapply tmr_wf_l, (wR _ _ h) | now symmetry].
    - eapply convtm_wfexp; [exact (whredtyL lr) | exact (wL _ _ h)
        | exact (wR _ _ h) | exact (wc _ _ h) | now eapply urefl].
  Qed.

  Definition escapeTerm {l Γ t u A} (lr : [Γ ||-< l > A ]) :
    [Γ ||-< l > t ≅ u : A | lr ] ->
    [Γ |- t : A].
  Proof. apply escapeTm. Qed.

  Definition escapeEqTerm {l Γ t u A} (lr : [Γ ||-< l > A ]) :
    [Γ ||-< l > t ≅ u : A | lr ] ->
    [Γ |- t ≅ u : A].
  Proof. apply escapeTm. Qed.

  Lemma escapeConv {l Γ A B} :
    [Γ ||-<l> A ≅ B] ->
    [Γ |- B].
  Proof. apply escapeTy. Qed.

End Escapes.

(** The instances of access to weak-head normal forms of the whole
    relation are given by refinement, as in LibLogRel.LogRelWhRedTy. *)

#[export] Hint Extern 0 (WhRedTyRel _ (LRAdequate _ (LogRel _))) =>
  notypeclasses refine whredTyLR : typeclass_instances.
#[export] Hint Extern 0 (WhRedTmRel _ _ _) =>
  notypeclasses refine (whredTmLR _) : typeclass_instances.

Ltac escape :=
  repeat lazymatch goal with
  | [H : [_ ||-< _ > _] |-  _ ] =>
    try
     (let Xl := fresh "EscL" H in
      let Xr := fresh "EscR" H in
      let X := fresh "Esc" H in
      pose proof (escapeTy H) as (Xl & Xr & X) );
    block H
  | [H : [_ ||-<_> _ ≅ _  : _ | ?RA ] |- _] =>
    try
     (let Xl := fresh "EscL" H in
      let Xr := fresh "EscR" H in
      let X := fresh "Esc" H in
      pose proof (escapeTm RA H) as (Xl & Xr & X) );
      block H
  end; unblock.
