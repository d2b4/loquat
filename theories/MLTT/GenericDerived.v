(** Derived rules of the generic typing interface of the MLTT core: simple
    arrows, the identity function and composition. Weakening a type by
    one variable is LibLogRel.SigIdGenericDerived's wft_wk1, named here
    by an abbreviation.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/GenericTyping.v at commit 9ca549d.

    System: MLTT. Layer: semantic metatheory.
    Dependencies: MLTT.GenericTyping, MLTT.GenericTypingProperties,
    MLTT.GenericTypingBundle, MLTT.GenericConsequences, MLTT.Syntax.All,
    LibLogRel.SigIdGenericDerived, MLTT.GenericTypingRenToWk, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses ssrbool.
From Loquat.MLTT.Syntax Require Import All.
From Loquat.MLTT Require Import GenericTyping GenericTypingProperties GenericTypingBundle
  GenericTypingRenToWk
  GenericConsequences.
From Loquat.LibLogRel Require SigIdGenericDerived.

Notation wft_wk1 := SigIdGenericDerived.wft_wk1.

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

  #[local] Hint Resolve tyr_wf_l tmr_wf_l : gen_typing.
  #[local] Hint Resolve redty_wk redty_term redty_refl redtm_wk redtm_app redtm_refl | 2 : gen_typing.
  #[local] Hint Resolve redtm_beta redtm_natElimZero redtm_natElimSucc | 2 : gen_typing.
  #[local] Hint Resolve  redtm_conv | 6 : gen_typing.
  #[local] Hint Extern 2 (RedClosureAlg _ _) => simple eapply redty_red : gen_typing.
  #[local] Hint Extern 2 (RedClosureAlg _ _) => simple eapply redtm_red : gen_typing.

  (** *** Derived typing, reduction and conversion judgements *)

  Lemma ty_var0 {Γ A} :
    [Γ |- A] ->
    [Γ ,, A |- tRel 0 : A⟨↑⟩].
  Proof.
    intros; refine (ty_var _ (in_here _ _)); gen_typing.
  Qed.

  Lemma wft_simple_arr {Γ A B} :
    [Γ |- A] ->
    [Γ |- B] ->
    [Γ |- arr A B].
  Proof.
    intros. eapply wft_prod; renToWk; tea.
    eapply wft_wk; gen_typing.
  Qed.

  Lemma convty_simple_arr {Γ A A' B B'} :
    [Γ |- A] ->
    [Γ |- A ≅ A'] ->
    [Γ |- B ≅ B'] ->
    [Γ |- arr A B ≅ arr A' B'].
  Proof.
    intros; eapply convty_prod; tea.
    renToWk; eapply convty_wk; gen_typing.
  Qed.

  Lemma ty_simple_app {Γ A B f a} :
    [Γ |- A] ->
    [Γ |- B] ->
    [Γ |- f : arr A B] ->
    [Γ |- a : A] ->
    [Γ |- tApp f a : B].
  Proof.
    intros. replace B with B⟨shift⟩[a..] by now asimpl.
    eapply ty_app; tea.
  Qed.

  #[local]
  Hint Resolve ty_simple_app : gen_typing.


End GenericConsequences.
