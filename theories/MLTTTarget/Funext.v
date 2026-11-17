(** Function extensionality as a type of D5, beside univalence and
    resizing of MLTTTarget.Axioms, and the context that assumes it
    without them: weak function extensionality at each level, a closed
    type in every well-formed context; the context [funext_axioms n],
    well formed; and, in every well-formed context extending it,
    function extensionality at each level up to its bound, a variable
    of its type. D5's judgments are unchanged: the axiom is a variable
    of the context, as univalence is.

    Source: Written here, following the HoTT book (Univalent Foundations
    Program, Homotopy Type Theory: Univalent Foundations of Mathematics,
    first edition, the online build held here), §4.9, Definition 4.9.1
    (p. 146), weak function extensionality, over Tarski universes. The
    definitions are LibLogRel.FunextAxiom's at D5's terms, the lemmas
    proved by LibLogRel.FunextAxiom and LibLogRel.FunextAxiomTyping,
    given this system's formation of universes and decoding of codes.

    System: MLTTTarget. Layer: specification.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericTyping GenericTypingProperties
  GenericTypingBundle.
From Loquat.MLTTTarget Require Import Axioms.
From Loquat.LibLogRel Require FunextAxiom FunextAxiomTyping.

(** ** The type and the context *)

(** [Π (A : U l) (P : El A → U l),
      (Π (x : El A), isContr (El (P x))) → isContr (Π (x : El A), El (P x))]. *)
Notation Funext := FunextAxiom.Funext.

(** The context that assumes function extensionality up to a level, and
    a context that extends it. *)
Notation funext_axioms := FunextAxiom.funext_axioms.
Notation FunextContext := FunextAxiom.FunextContext.
Notation funext_level := FunextAxiom.funext_level.
Notation funext_local := FunextAxiom.funext_local.
Notation extends_funext := FunextAxiom.extends_funext.
Notation funext_axioms_FunextContext := FunextAxiom.funext_axioms_FunextContext.
Notation FunextContext_cons := FunextAxiom.FunextContext_cons.

(** In [funext_axioms n], function extensionality at level [l] is at
    index [n - l]. *)
Notation funext_index := FunextAxiom.funext_index.

(** Function extensionality is closed. *)
Lemma Funext_ren l ρ : (Funext l)⟨ρ⟩ = Funext l.
Proof. apply FunextAxiom.Funext_ren. Qed.

Lemma Funext_subst l σ : (Funext l)[σ] = Funext l.
Proof. apply FunextAxiom.Funext_subst. Qed.

(** ** Typing *)

Section FunextTyping.
  Context `{ta : tag}
  `{!WfContext ta} `{!WfType ta} `{!Typing ta}
  `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
  `{!RedType ta} `{!RedTerm ta}
  `{!WfContextProperties} `{!WfTypeBaseProperties ta} `{!WfTypeProperties ta}
  `{!WfTypeLevelProperties}
  `{!TypingBaseProperties ta} `{!TypingProperties ta}
  `{!TypingLevelProperties} `{!ConvTypeBaseProperties ta}
  `{!ConvTypeProperties ta} `{!ConvTypeLevelProperties}
  `{!ConvTermBaseProperties ta} `{!ConvTermProperties ta}
  `{!ConvTermLevelProperties}
  `{!ConvNeuBaseProperties ta} `{!ConvNeuProperties ta} `{!ConvNeuLevelProperties}
  `{!RedTypeProperties ta} `{!RedTypeElProperties}
  `{!RedTermBaseProperties ta} `{!RedTermProperties ta} `{!RedTermLevelProperties}.

  Lemma wft_Funext {Γ} l : [|- Γ] -> [Γ |- Funext l].
  Proof.
    apply FunextAxiomTyping.wft_Funext.
    - intros; now apply wft_U.
    - intros; now eapply wft_el.
  Qed.

  Lemma wfc_funext_axioms n : [|- funext_axioms n].
  Proof.
    apply FunextAxiomTyping.wfc_funext_axioms.
    - intros; now apply wft_U.
    - intros; now eapply wft_el.
  Qed.

  Theorem ty_funext_axiom {Γ} (D : FunextContext Γ) l : l <= funext_level D -> [|- Γ] ->
    [Γ |- tRel (length (funext_local D) + funext_index (funext_level D) l) : Funext l].
  Proof.
    apply FunextAxiomTyping.ty_funext_axiom.
  Qed.

End FunextTyping.
