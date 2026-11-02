(** Typed reduction of a generic typing instance of the MLTT core is
    deterministic, and weak-head normal forms do not reduce, lifted from
    untyped reduction. The lemmas are generic over the terms and come
    from LibLogRel.GenericDeterminism, which this file re-exports; the
    facts of untyped reduction they use are the instance WhRedLaws_term
    here. The lemmas that name the forms of functions and pairs, and
    redtmwf_det, a headline theorem, stay here.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/GenericTyping.v at commit 9ca549d. The lemma on pairs is
    removed.

    System: MLTT. Layer: semantic metatheory.
    Dependencies: MLTT.GenericTyping, MLTT.GenericTypingProperties,
    MLTT.GenericTypingBundle, MLTT.GenericConsequences, MLTT.Syntax.All,
    LibLogRel.GenericDeterminism, MLTT.GenericTypingRenToWk, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses ssrbool.
From Loquat.MLTT.Syntax Require Import All.
From Loquat.MLTT Require Import GenericTyping GenericTypingProperties GenericTypingBundle
  GenericTypingRenToWk GenericConsequences.
From Loquat.LibLogRel Require Export GenericDeterminism.

#[export] Instance WhRedLaws_term : WhRedLaws isType whnf whne RedClosureAlg :=
  {| whnf_of_whne := @whnf_whne ; whnf_of_isType := isType_whnf ;
     red_whnf_eq := red_whnf ; red_whnf_det := whred_det |}.

Section GenericConsequences.
  Context `{ta : tag}
  `{!WfContext ta} `{!WfType ta} `{!Typing ta}
  `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
  `{!RedType ta} `{!RedTerm ta}
  `{!WfContextProperties} `{!WfTypeBaseProperties ta} `{!WfTypeUnivProperties ta}
  `{!TypingBaseProperties ta} `{!WfTypeProperties}
  `{!TypingProperties} `{!ConvTypeProperties}
  `{!ConvTypeBaseProperties ta} `{!ConvTypeUnivProperties ta} `{!ConvTermBaseProperties ta}
  `{!ConvTermProperties} `{!ConvNeuBaseProperties ta}
  `{!ConvNeuProperties}
  `{!RedTypeProperties ta} `{!RedTermBaseProperties ta}
  `{!RedTermProperties}.

  Lemma redtmwf_det {Γ t u u' A A'} :
    whnf u -> whnf u' ->
    [Γ |- t :⤳*: u : A] -> [Γ |- t :⤳*: u' : A'] ->
    u = u'.
  Proof.
    intros ?? [] [].
    eapply whred_det; tea.
    all: now eapply redtm_sound.
  Qed.

  Lemma isWfFun_isFun : forall Γ A B t, isWfFun Γ A B t -> isFun t.
  Proof.
  intros * []; constructor; now eapply convneu_whne.
  Qed.


End GenericConsequences.

#[export] Hint Resolve tyr_wf_l tmr_wf_l well_typed_well_formed : gen_typing.
#[export] Hint Resolve redtywf_wk redtywf_term redtywf_refl redtmwf_wk redtmwf_app redtmwf_refl redtm_beta redtmwf_natElimZero | 2 : gen_typing.
#[export] Hint Extern 2 (RedClosureAlg _ _) => simple eapply redtywf_red : gen_typing.
#[export] Hint Extern 2 (RedClosureAlg _ _) => simple eapply redtmwf_red : gen_typing.
#[export] Hint Resolve  redtmwf_conv | 6 : gen_typing.
