(** First consequences of the generic typing interface of D2-W:
    well-typed reduction. Conversion up to equality of indices is
    generic over the terms and comes from LibLogRel.GenericProperties,
    which this file re-exports; the first lemmas on well-formed
    reduction come from LibLogRel.RedTypeProperties and
    LibLogRel.RedTermBaseProperties.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/GenericTyping.v at commit 9ca549d.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: LibLogRel.GenericProperties, MLTTSigmaId_WeakJ.GenericTyping,
    MLTTSigmaId_WeakJ.GenericTypingProperties,
    MLTTSigmaId_WeakJ.GenericTypingBundle, MLTTSigmaId_WeakJ.Syntax.All, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses ssrbool.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericTyping GenericTypingProperties GenericTypingBundle.
From Loquat.LibLogRel Require Export GenericProperties.

(** ** Easy consequences of the previous properties. *)

Section GenericConsequences.
  Context `{ta : tag}
  `{!WfContext ta} `{!WfType ta} `{!Typing ta}
  `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
  `{!RedType ta} `{!RedTerm ta}
  `{!WfContextProperties} `{!WfTypeBaseProperties ta}
  `{!TypingBaseProperties ta} `{!WfTypeProperties ta}
  `{!TypingProperties ta} `{!ConvTypeProperties ta}
  `{!ConvTypeBaseProperties ta} `{!ConvTermBaseProperties ta}
  `{!ConvTermProperties ta} `{!ConvNeuBaseProperties ta}
  `{!ConvNeuProperties ta}
  `{!RedTypeProperties ta} `{!RedTermBaseProperties ta}
  `{!RedTermProperties ta}.

  (** *** Properties of well-typed reduction *)

  #[local] Hint Resolve tyr_wf_l tmr_wf_l : gen_typing.
  #[local] Hint Resolve redty_wk redty_term redty_refl redtm_wk redtm_refl | 2 : gen_typing.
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

  Lemma redtywf_wk {Γ Δ A B} (ρ : Δ ≤ Γ) :
      [|- Δ ] -> [Γ |- A :⤳*: B] -> [Δ |- A⟨ρ⟩ :⤳*: B⟨ρ⟩].
  Proof.
    intros ? []; constructor; gen_typing.
  Qed.

  Lemma redtywf_term {Γ A B} :
      [ Γ |- A :⤳*: B : U] -> [Γ |- A :⤳*: B ].
  Proof.
    intros []; constructor; gen_typing.
  Qed.

  (** Almost all of the RedTermProperties can be derived
    for the well-formed reduction [Γ |- t :⤳*: u : A]
    but for application (which requires stability of typing under substitution). *)

  Definition redtmwf_wk {Γ Δ t u A} (ρ : Δ ≤ Γ) :
      [|- Δ ] -> [Γ |- t :⤳*: u : A] -> [Δ |- t⟨ρ⟩ :⤳*: u⟨ρ⟩ : A⟨ρ⟩].
  Proof.  intros ? []; constructor; gen_typing. Qed.

  Definition redtmwf_conv {Γ} {t u A B} :
      [Γ |- t :⤳*: u : A] ->
      [Γ |- A ≅ B ] ->
      [Γ |- t :⤳*: u : B].
  Proof.
    intros [wfl red] ?.
    constructor.
    all: gen_typing.
  Qed.

  Definition convty_wfexp {Γ A A' B B'} :
    [Γ |- A :⤳*: A'] ->
    [Γ |- B :⤳*: B'] ->
    [Γ |- A' ≅ B'] ->
    [Γ |- A ≅ B].
  Proof.
    intros; eapply convty_exp; gtyping.
  Qed.

  Definition convtm_wfexp {Γ A A' t t' u u'} :
    [Γ |- A :⤳*: A'] ->
    [Γ |- t :⤳*: t' : A'] ->
    [Γ |- u :⤳*: u' : A'] ->
    [Γ |- t' ≅ u' : A'] ->
    [Γ |- A' ≅ A'] ->
    [Γ |- t ≅ u : A].
  Proof.
    intros.
    assert [Γ |- A' ≅ A] by (eapply convty_wfexp; tea; gtyping).
    eapply convtm_conv; tea.
    eapply convtm_exp; tea; gtyping.
  Qed.

  Lemma redtmwf_app {Γ A B f f' t} :
    [ Γ |- f :⤳*: f' : tProd A B ] ->
    [ Γ |- t : A ] ->
    [ Γ |- tApp f t :⤳*: tApp f' t : B[t..] ].
  Proof.
    intros [] ?; constructor; gen_typing.
  Qed.

  Lemma redtmwf_appwk {Γ Δ A B B' t u a} (ρ : Δ ≤ Γ) :
    [Γ |- t :⤳*: u : tProd A B] ->
    [Δ |- a : A⟨ρ⟩] ->
    B' = B⟨upRen_term_term ρ⟩[a..] ->
    [Δ |- tApp t⟨ρ⟩ a :⤳*: tApp u⟨ρ⟩ a : B'].
  Proof.
    intros redtu **.
    eapply redtmwf_meta_conv_ty; tea.
    eapply redtmwf_app; tea.
    unshelve eapply (redtmwf_wk ρ _ redtu).
    gen_typing.
  Qed.

  Lemma redtmwf_natElimZero {Γ P hz hs} :
    [Γ ,, tNat |- P ] ->
    [Γ |- hz : P[tZero..]] ->
    [Γ |- hs : elimSuccHypTy P] ->
    [Γ |- tNatElim P hz hs tZero :⤳*: hz : P[tZero..]].
  Proof.
    intros ???; constructor; tea; gen_typing.
  Qed.

End GenericConsequences.
