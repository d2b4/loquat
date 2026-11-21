(** Stability of D5's axioms under weakening. Stability under
    well-formed weakenings applies to D5's judgments unchanged;
    this file adds that the axioms stay available after any extension of
    the context: in every well-formed context of D5, univalence and
    resizing at each level up to the context's bound are variables of
    their types.

    Source: Written here, for the axioms of MLTTTarget.Axioms. The
    statements are LibLogRel.UnivalenceAxiomsWeakening's at this
    system's terms and judgments, proved by it.

    System: MLTTTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericTyping GenericTypingProperties.
From Loquat.MLTTTarget Require Import Axioms.
From Loquat.LibLogRel Require UnivalenceAxiomsWeakening.

(** ** Where the axioms are *)

(** In [axioms n], resizing at level [l] is at index [2 * (n - l)] and
    univalence at the next index. *)
Notation resize_index := UnivalenceAxiomsWeakening.resize_index.
Notation ua_index := UnivalenceAxiomsWeakening.ua_index.

(** ** The axioms in a context of D5 *)

Section AxiomVariables.
  Context `{ta : tag}
  `{!WfContext ta} `{!WfType ta} `{!Typing ta}
  `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
  `{!RedType ta} `{!RedTerm ta}
  `{!WfContextProperties} `{!WfTypeBaseProperties ta} `{!WfTypeProperties ta}
  `{!WfTypeLevelProperties ta}
  `{!TypingBaseProperties ta} `{!TypingProperties ta}
  `{!TypingLevelProperties ta}.

  Theorem ty_ua_axiom {Γ} (D : D5Context Γ) l : l <= axioms_level D -> [|- Γ] ->
    [Γ |- tRel (length (local_context D) + ua_index (axioms_level D) l) : UA l].
  Proof.
    apply UnivalenceAxiomsWeakening.ty_ua_axiom.
  Qed.

  Theorem ty_resize_axiom {Γ} (D : D5Context Γ) l : l <= axioms_level D -> [|- Γ] ->
    [Γ |- tRel (length (local_context D) + resize_index (axioms_level D) l) : Resize l].
  Proof.
    apply UnivalenceAxiomsWeakening.ty_resize_axiom.
  Qed.

End AxiomVariables.
