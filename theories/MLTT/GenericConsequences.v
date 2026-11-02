(** First consequences of the generic typing interface of the MLTT core:
    well-typed reduction. Conversion up to equality of indices is
    generic over the terms and comes from LibLogRel.GenericProperties,
    which this file re-exports; the first lemmas on well-formed
    reduction come from LibLogRel.RedTypeProperties and
    LibLogRel.RedTermBaseProperties, with the weakening and conversion
    of well-formed reduction of terms. The weakening of well-formed
    reduction of types and the expansion of conversion, which need only
    the base classes, are LibLogRel.SigIdGenericConsequences's lemmas,
    named here by abbreviations.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/GenericTyping.v at commit 9ca549d.

    System: MLTT. Layer: semantic metatheory.
    Dependencies: LibLogRel.GenericProperties,
    LibLogRel.SigIdGenericConsequences, MLTT.GenericTyping,
    MLTT.GenericTypingProperties,
    MLTT.GenericTypingBundle, MLTT.Syntax.All, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses ssrbool.
From Loquat.MLTT.Syntax Require Import All.
From Loquat.MLTT Require Import GenericTyping GenericTypingProperties GenericTypingBundle.
From Loquat.LibLogRel Require Export GenericProperties.
From Loquat.LibLogRel Require SigIdGenericConsequences.

Notation redtywf_wk := SigIdGenericConsequences.redtywf_wk.
Notation redtywf_term := SigIdGenericConsequences.redtywf_term.
Notation convty_wfexp := SigIdGenericConsequences.convty_wfexp.
Notation convtm_wfexp := SigIdGenericConsequences.convtm_wfexp.

(** ** Easy consequences of the previous properties. *)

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

  (** *** Properties of well-typed reduction *)

  #[local] Hint Resolve tyr_wf_l tmr_wf_l : gen_typing.
  #[local] Hint Resolve redty_wk redty_term redty_refl redtm_wk redtm_app redtm_refl | 2 : gen_typing.
  #[local] Hint Resolve redtm_beta redtm_natElimZero redtm_natElimSucc | 2 : gen_typing.
  #[local] Hint Resolve  redtm_conv | 6 : gen_typing.

  #[local] Hint Extern 2 (RedClosureAlg _ _) => simple eapply redty_red : gen_typing.
  #[local] Hint Extern 2 (RedClosureAlg _ _) => simple eapply redtm_red : gen_typing.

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
