(** Typed reduction of a generic typing instance of D5-Ind: its first
    consequence at decodings, redtywf_el, and its determinism, with weak-head
    normal forms that do not reduce, lifted from untyped reduction: D5's
    GenericConsequences.v and GenericDeterminism.v, at this system's
    terms, in one file. The lemmas generic over the terms come from
    LibLogRel.SigIdGenericConsequences and LibLogRel.GenericDeterminism,
    which this file re-exports, given the
    facts of D5-Ind's untyped reduction as the instance WhRedLaws_term,
    its weak-head normal forms at the term formers as WhTermLaws_term,
    and the laws of its neutrals and term formers as
    TermFormerLaws_term.

    Source: Adapted from D5's GenericConsequences.v and
    GenericDeterminism.v, themselves adapted from LogRel-Coq (Adjedj,
    Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à la Coq,
    CPP 2024), file theories/GenericTyping.v at commit 9ca549d.

    System: MLTTTarget_Ind. Layer: semantic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTTarget_Ind.Syntax Require Import All.
From Loquat.MLTTTarget_Ind Require Import GenericTyping
  GenericTypingProperties GenericTypingBundle.
From Loquat.LibLogRel Require TermFormerLaws.
From Loquat.LibLogRel Require Export SigIdGenericConsequences GenericDeterminism.

(** ** Easy consequences of the previous properties. *)

Section GenericConsequencesEl.
  Context {Σ : Signature} `{ta : tag}
  `{!WfContext ta} `{!WfType ta} `{!Typing ta}
  `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
  `{!RedType ta} `{!RedTerm ta}
  `{!WfContextProperties} `{!WfTypeBaseProperties ta} `{!WfTypeProperties ta}
  `{!WfTypeLevelProperties ta}
  `{!TypingBaseProperties ta} `{!TypingProperties ta}
  `{!TypingLevelProperties ta} `{!ConvTypeBaseProperties ta}
  `{!ConvTypeProperties ta} `{!ConvTypeLevelProperties ta}
  `{!ConvTermBaseProperties ta} `{!ConvTermProperties ta}
  `{!ConvTermLevelProperties ta}
  `{!ConvNeuBaseProperties ta} `{!ConvNeuProperties ta} `{!ConvNeuLevelProperties}
  `{!RedTypeProperties ta} `{!RedTypeElProperties}
  `{!RedTermBaseProperties ta} `{!RedTermProperties ta} `{!RedTermLevelProperties}.

  (** *** Properties of well-typed reduction *)

  #[local] Hint Resolve tyr_wf_l tmr_wf_l : gen_typing.
  #[local] Hint Resolve redty_wk redty_el redty_refl redtm_wk redtm_refl | 2 : gen_typing.
  (* The fields that mention a term former taken by instance resolution
     are hints under a pattern. *)
  #[local] Hint Extern 2 [ _ |- tApp _ _ ⤳* _ : _ ] =>
    simple eapply redtm_app : gen_typing.
  #[local] Hint Extern 2 [ _ |- tApp (tLambda _ _) _ ⤳* _ : _ ] =>
    simple eapply redtm_beta : gen_typing.
  #[local] Hint Extern 2 [ _ |- tNatElim _ _ _ tZero ⤳* _ : _ ] =>
    simple eapply redtm_natElimZero : gen_typing.
  #[local] Hint Extern 2 [ _ |- tNatElim _ _ _ (tSucc _) ⤳* _ : _ ] =>
    simple eapply redtm_natElimSucc : gen_typing.
  #[local] Hint Resolve  redtm_conv | 6 : gen_typing.

  #[local] Hint Extern 2 (RedClosureAlg _ _) => simple eapply redty_red : gen_typing.
  #[local] Hint Extern 2 (RedClosureAlg _ _) => simple eapply redtm_red : gen_typing.

  Lemma redtywf_el {Γ l a a'} :
      [ Γ |- a :⤳*: a' : U l] -> [Γ |- tEl a :⤳*: tEl a' ].
  Proof.
    intros []; constructor; gen_typing.
  Qed.

End GenericConsequencesEl.

#[export] Instance WhRedLaws_term {Σ : Signature} : WhRedLaws isType whnf whne RedClosureAlg :=
  {| whnf_of_whne := @whnf_whne ; whnf_of_isType := isType_whnf ;
     red_whnf_eq := red_whnf ; red_whnf_det := whred_det |}.

#[export] Instance WhTermLaws_term : WhTermLaws whnf :=
  {| whnf_Lam _ _ := whnf_tLambda ; whnf_Zero := whnf_tZero ;
     whnf_Succ _ := whnf_tSucc ; whnf_Pair _ _ _ _ := whnf_tPair ;
     whnf_Refl _ _ := whnf_tRefl |}.

(** Neutrals are not values, and the term formers are injective, as
    LibLogRel's TermFormerLaws states for its generic cases. *)
#[export] Instance TermFormerLaws_term : TermFormerLaws.TermFormerLaws whne.
Proof.
  constructor.
  - intros h; inversion h.
  - intros n h; inversion h.
  - intros A x h; inversion h.
  - intros n e; discriminate e.
  - intros n n' e; now injection e.
  - intros A A' x x' e; injection e; intros -> ->; split; reflexivity.
  - intros A A' B B' e; injection e; intros -> ->; split; reflexivity.
  - intros A A' B B' e; injection e; intros -> ->; split; reflexivity.
  - intros A A' x x' y y' e; injection e; intros -> -> ->; repeat split.
Qed.

Section GenericConsequences.
  Context {Σ : Signature} `{ta : tag}
  `{!WfContext ta} `{!WfType ta} `{!Typing ta}
  `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
  `{!RedType ta} `{!RedTerm ta}
  `{!WfContextProperties} `{!WfTypeBaseProperties ta} `{!WfTypeProperties ta}
  `{!WfTypeLevelProperties ta}
  `{!TypingBaseProperties ta} `{!TypingProperties ta}
  `{!TypingLevelProperties ta} `{!ConvTypeBaseProperties ta}
  `{!ConvTypeProperties ta} `{!ConvTypeLevelProperties ta}
  `{!ConvTermBaseProperties ta} `{!ConvTermProperties ta}
  `{!ConvTermLevelProperties ta}
  `{!ConvNeuBaseProperties ta} `{!ConvNeuProperties ta} `{!ConvNeuLevelProperties}
  `{!RedTypeProperties ta} `{!RedTypeElProperties}
  `{!RedTermBaseProperties ta} `{!RedTermProperties ta} `{!RedTermLevelProperties}.

  Lemma redtmwf_det {Γ t u u' A A'} :
    whnf u -> whnf u' ->
    [Γ |- t :⤳*: u : A] -> [Γ |- t :⤳*: u' : A'] ->
    u = u'.
  Proof.
    intros ?? [] [].
    eapply whred_det; tea.
    all: now eapply redtm_sound.
  Qed.

  Lemma isWfPair_isPair : forall Γ A B t, isWfPair Γ A B t -> isPair t.
  Proof.
  intros * []; constructor; now eapply convneu_whne.
  Qed.

End GenericConsequences.

#[export] Hint Resolve tyr_wf_l tmr_wf_l well_typed_well_formed : gen_typing.
#[export] Hint Resolve redtywf_wk redtywf_el redtywf_refl redtmwf_wk redtmwf_refl | 2 : gen_typing.
(* The lemmas that mention a term former taken by instance resolution
   are hints under a pattern. *)
#[export] Hint Extern 2 [ _ |- tApp _ _ :⤳*: _ : _ ] =>
  simple eapply redtmwf_app : gen_typing.
#[export] Hint Extern 2 [ _ |- tNatElim _ _ _ tZero :⤳*: _ : _ ] =>
  simple eapply redtmwf_natElimZero : gen_typing.
#[export] Hint Extern 2 [ _ |- tApp (tLambda _ _) _ ⤳* _ : _ ] =>
  simple eapply redtm_beta : gen_typing.
#[export] Hint Extern 2 (RedClosureAlg _ _) => simple eapply redtywf_red : gen_typing.
#[export] Hint Extern 2 (RedClosureAlg _ _) => simple eapply redtmwf_red : gen_typing.
#[export] Hint Resolve  redtmwf_conv | 6 : gen_typing.
