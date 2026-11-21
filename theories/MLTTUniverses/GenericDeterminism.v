(** Typed reduction of a generic typing instance of D3 is
    deterministic, and weak-head normal forms do not reduce, lifted from
    untyped reduction. The lemmas generic over the terms come from
    LibLogRel.GenericDeterminism, which this file re-exports, given the
    facts of D3's untyped reduction as the instance WhRedLaws_term, and
    its weak-head normal forms at the term formers as WhTermLaws_term,
    and the laws of its neutrals and term formers as
    TermFormerLaws_term;
    this file keeps redtmwf_det and the lemmas that name D3's forms of
    functions and pairs.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/GenericTyping.v at commit 9ca549d.

    System: MLTTUniverses. Layer: semantic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses ssrbool.
From Loquat.MLTTUniverses.Syntax Require Import All.
From Loquat.MLTTUniverses Require Import GenericTyping GenericTypingProperties
  GenericTypingBundle GenericConsequences.
From Loquat.LibLogRel Require TermFormerLaws.
From Loquat.LibLogRel Require Export GenericDeterminism.

#[export] Instance WhRedLaws_term : WhRedLaws isType whnf whne RedClosureAlg :=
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
  Context `{ta : tag}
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
  `{!ConvNeuBaseProperties ta} `{!ConvNeuProperties ta} `{!ConvNeuLevelProperties ta}
  `{!RedTypeProperties ta} `{!RedTypeElProperties ta}
  `{!RedTermBaseProperties ta} `{!RedTermProperties ta} `{!RedTermLevelProperties ta}.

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
