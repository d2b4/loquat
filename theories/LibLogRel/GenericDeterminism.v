(** Typed reduction of a generic typing instance of the systems built
    from LogRel-Coq is deterministic, and weak-head normal forms do not
    reduce, lifted from untyped reduction, generic over the terms. The
    facts of untyped reduction used are the class WhRedLaws, which each
    system gives from the lemmas of its Syntax files (whnf_whne,
    isType_whnf, red_whnf and whred_det). Each system's
    GenericDeterminism.v re-exports this file and keeps the lemmas that
    name its forms of functions and pairs, and redtmwf_det, a headline
    theorem of each system.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/GenericTyping.v at commit 9ca549d: the lemmas redtm_whnf to
    whredtm_whnf but redtmwf_det. Moved here from the copies of
    GenericDeterminism.v in MLTT, MLTTSigmaId and MLTTSigmaId_WeakJ,
    with the terms, the weak-head normal forms and the untyped reduction
    made parameters, and the proof of whredtm_ty_det by gen_typing
    written with the lemmas it uses. The class WhRedLaws is written
    here.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel.Tactics, LibLogRel.JudgmentNotations,
    LibLogRel.GenericJudgments, LibLogRel.RedTypeProperties,
    LibLogRel.RedTermBaseProperties, LibLogRel.AutoSubst,
    LibLogRel.Syntax.RenamingLaws.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Tactics JudgmentNotations
  GenericJudgments RedTypeProperties RedTermBaseProperties.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws.

(** The facts of untyped reduction that the lemmas below lift: neutral
    terms and types in weak-head normal form are weak-head normal forms,
    a weak-head normal form reduces only to itself, and reduction to a
    weak-head normal form is deterministic. *)

Class WhRedLaws {term : Set} (isType whnf whne : term -> Type)
  (red : term -> term -> Type) := {
  whnf_of_whne {t} : whne t -> whnf t ;
  whnf_of_isType {A} : isType A -> whnf A ;
  red_whnf_eq {t u} : red t u -> whnf t -> t = u ;
  red_whnf_det {t u u'} :
    whnf u -> whnf u' -> red t u -> red t u' -> u = u' ;
}.

Section GenericDeterminism.

  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {Laws : RenamingLaws term} {U : term} {red : term -> term -> Set}
    {isType whnf whne : term -> Type}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}
    `{!RedTypeProperties (term := term) (red := red) (ta := ta)}
    `{!RedTypeTermProperties (term := term) (U := U) (ta := ta)}
    `{!RedTermBaseProperties (term := term) (red := red) (ta := ta)}
    `{!WhRedLaws isType whnf whne red}.

  (** *** Lifting determinism properties from untyped reduction to typed reduction. *)

  Lemma redtm_whnf {Γ t u A} : [Γ |- t ⤳* u : A] -> whnf t -> t = u.
  Proof.
    intros.
    apply red_whnf_eq; [|assumption].
    now eapply redtm_sound.
  Qed.

  Lemma redtmwf_whnf {Γ t u A} : [Γ |- t :⤳*: u : A] -> whnf t -> t = u.
  Proof.
    intros []; now eapply redtm_whnf.
  Qed.

  Lemma redtmwf_whne {Γ t u A} : [Γ |- t :⤳*: u : A] -> whne t -> t = u.
  Proof.
    intros ? ?%whnf_of_whne; now eapply redtmwf_whnf.
  Qed.

  Lemma redty_whnf {Γ A B} : [Γ |- A ⤳* B] -> whnf A -> A = B.
  Proof.
    intros.
    apply red_whnf_eq; [|eassumption].
    now eapply redty_sound.
  Qed.

  Lemma redtywf_whnf {Γ A B} : [Γ |- A :⤳*: B] -> whnf A -> A = B.
  Proof.
    intros []; now eapply redty_whnf.
  Qed.

  Lemma redtywf_whne {Γ A B} : [Γ |- A :⤳*: B] -> whne A -> A = B.
  Proof.
    intros ? ?%whnf_of_whne; now eapply redtywf_whnf.
  Qed.

  Lemma redtywf_det {Γ A B B'} :
    whnf B -> whnf B' ->
    [Γ |- A :⤳*: B] -> [Γ |- A :⤳*: B'] ->
    B = B'.
  Proof.
    intros ?? [] [].
    eapply red_whnf_det; tea.
    all: now eapply redty_sound.
  Qed.

  Lemma whredtm_det {Γ t A A'} (red1 : TermRedWhnf whnf Γ A t)
    (red2 : TermRedWhnf whnf Γ A' t) :
    red1.(tmred_whnf) = red2.(tmred_whnf).
  Proof.
    destruct red1 as [? []], red2 as [? []]; cbn.
    eapply red_whnf_det; tea.
    all: now eapply redtm_sound.
  Qed.

  Lemma whredty_det {Γ A} (red1 : TypeRedWhnf isType Γ A)
    (red2 : TypeRedWhnf isType Γ A) :
   red1.(tyred_whnf) = red2.(tyred_whnf).
  Proof.
    destruct red1 as [? []], red2 as [? []]; cbn.
    eapply red_whnf_det.
    1,2: now eapply whnf_of_isType.
    all: now eapply redty_sound.
  Qed.

  Lemma whredtm_ty_det {Γ t A} (whrty : TypeRedWhnf isType Γ t)
    (whrtm : TermRedWhnf whnf Γ A t) :
    whrty.(tyred_whnf) = whrtm.(tmred_whnf).
  Proof.
    destruct whrty as [? [] ?], whrtm as [? [] ?]; cbn.
    eapply red_whnf_det; [now eapply whnf_of_isType | tea | ..].
    - now eapply redty_sound.
    - now eapply redtm_sound.
  Qed.

  Lemma whredty_whnf {Γ A} (whA : TypeRedWhnf isType Γ A) :
    whnf A -> A = whA.(tyred_whnf).
  Proof.
    destruct whA; cbn; now eapply redtywf_whnf.
  Qed.

  Lemma whredtm_whnf {Γ A t} (wht : TermRedWhnf whnf Γ A t) :
    whnf t -> t = wht.(tmred_whnf).
  Proof.
    destruct wht; cbn; now eapply redtmwf_whnf.
  Qed.

End GenericDeterminism.
