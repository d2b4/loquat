(** First consequences of the generic typing interface of D2-W:
    well-typed reduction. Conversion up to equality of indices is
    generic over the terms and comes from LibLogRel.GenericProperties,
    and the lemmas on well-typed reduction, but for redtmwf_appwk, come
    from LibLogRel.SigIdGenericConsequences; this file re-exports both.
    The first lemmas on well-formed reduction come from
    LibLogRel.RedTypeProperties and LibLogRel.RedTermBaseProperties.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/GenericTyping.v at commit 9ca549d.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: LibLogRel.GenericProperties,
    LibLogRel.SigIdGenericConsequences, MLTTSigmaId_WeakJ.GenericTyping,
    MLTTSigmaId_WeakJ.GenericTypingProperties,
    MLTTSigmaId_WeakJ.GenericTypingBundle, MLTTSigmaId_WeakJ.Syntax.All, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses ssrbool.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericTyping GenericTypingProperties GenericTypingBundle.
From Loquat.LibLogRel Require Export GenericProperties SigIdGenericConsequences.

(** ** Easy consequences of the previous properties. *)

Section GenericConsequences.
  Context `{ta : tag}
  `{!WfContext ta} `{!WfType ta} `{!Typing ta}
  `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
  `{!RedType ta} `{!RedTerm ta}
  `{!WfContextProperties} `{!WfTypeBaseProperties ta} `{!WfTypeUnivProperties ta}
  `{!TypingBaseProperties ta} `{!WfTypeProperties ta}
  `{!TypingProperties ta} `{!TypingUnivProperties ta} `{!ConvTypeProperties ta}
  `{!ConvTypeBaseProperties ta} `{!ConvTypeUnivProperties ta} `{!ConvTermBaseProperties ta}
  `{!ConvTermProperties ta} `{!ConvTermUnivProperties ta} `{!ConvNeuBaseProperties ta}
  `{!ConvNeuProperties ta}
  `{!RedTypeProperties ta} `{!RedTermBaseProperties ta}
  `{!RedTermProperties ta}.

  (** *** Properties of well-typed reduction *)

  (** Renaming a Π type needs the system's terms. *)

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

End GenericConsequences.
