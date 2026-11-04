(** Stability of D4 under weakening. D4's judgments are D3's, so D3's
    stability under well-formed weakenings applies to them unchanged;
    this file adds that the axioms stay available after any extension of
    the context: in every well-formed context of D4, univalence and
    resizing at each level up to the context's bound are variables of
    their types.

    Source: Written here, for the axioms of MLTTUnivalence.Axioms. The
    statements are LibLogRel.UnivalenceAxiomsWeakening's at this
    system's terms and judgments, proved by it.

    System: MLTTUnivalence. Layer: syntactic metatheory.
    Dependencies: MLTTUniverses.Syntax.All, MLTTUniverses.GenericTyping,
    MLTTUniverses.GenericTypingProperties, MLTTUnivalence.Axioms,
    LibLogRel.UnivalenceAxiomsWeakening.

    License: MIT. *)

From Loquat.MLTTUniverses.Syntax Require Import All.
From Loquat.MLTTUniverses Require Import GenericTyping GenericTypingProperties.
From Loquat.MLTTUnivalence Require Import Axioms.
From Loquat.LibLogRel Require UnivalenceAxiomsWeakening.

(** ** Where the axioms are *)

(** In [axioms n], resizing at level [l] is at index [2 * (n - l)] and
    univalence at the next index. *)
Notation resize_index := UnivalenceAxiomsWeakening.resize_index.
Notation ua_index := UnivalenceAxiomsWeakening.ua_index.

(** A variable of a closed type keeps its type after the context is
    extended. *)
Lemma in_ctx_app_closed {Γ n d} Ξ :
  (forall ρ, d⟨ρ⟩ = d) -> in_ctx Γ n d -> in_ctx (Γ ,,, Ξ) (length Ξ + n) d.
Proof. apply UnivalenceAxiomsWeakening.in_ctx_app_closed. Qed.

Lemma in_axioms_UA n l : l <= n -> in_ctx (axioms n) (ua_index n l) (UA l).
Proof. apply UnivalenceAxiomsWeakening.in_axioms_UA. Qed.

Lemma in_axioms_Resize n l : l <= n ->
  in_ctx (axioms n) (resize_index n l) (Resize l).
Proof. apply UnivalenceAxiomsWeakening.in_axioms_Resize. Qed.

(** ** The axioms in a context of D4 *)

Section AxiomVariables.
  Context `{ta : tag}
  `{!WfContext ta} `{!WfType ta} `{!Typing ta}
  `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
  `{!RedType ta} `{!RedTerm ta}
  `{!WfContextProperties} `{!WfTypeBaseProperties ta} `{!WfTypeProperties ta}
  `{!WfTypeLevelProperties}
  `{!TypingBaseProperties ta} `{!TypingProperties ta}
  `{!TypingLevelProperties}.

  Theorem ty_ua_axiom {Γ} (D : D4Context Γ) l : l <= axioms_level D -> [|- Γ] ->
    [Γ |- tRel (length (local_context D) + ua_index (axioms_level D) l) : UA l].
  Proof.
    apply UnivalenceAxiomsWeakening.ty_ua_axiom.
  Qed.

  Theorem ty_resize_axiom {Γ} (D : D4Context Γ) l : l <= axioms_level D -> [|- Γ] ->
    [Γ |- tRel (length (local_context D) + resize_index (axioms_level D) l) : Resize l].
  Proof.
    apply UnivalenceAxiomsWeakening.ty_resize_axiom.
  Qed.

End AxiomVariables.
