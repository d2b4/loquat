(** Stability of D4 under weakening. D4's judgments are D3's, so D3's
    stability under well-formed weakenings applies to them unchanged;
    this file adds that the axioms stay available after any extension of
    the context: in every well-formed context of D4, univalence and
    resizing at each level up to the context's bound are variables of
    their types.

    Source: Written here, for the axioms of MLTTUnivalence.Axioms.

    System: MLTTUnivalence. Layer: syntactic metatheory.
    Dependencies: MLTTUniverses.Syntax.All, MLTTUniverses.GenericTyping,
    MLTTUniverses.GenericTypingProperties, MLTTUnivalence.Axioms, Stdlib.

    License: MIT. *)

From Stdlib Require Import Lia PeanoNat.
From Loquat.MLTTUniverses.Syntax Require Import All.
From Loquat.MLTTUniverses Require Import GenericTyping GenericTypingProperties.
From Loquat.MLTTUnivalence Require Import Axioms.

(** ** Where the axioms are *)

(** In [axioms n], resizing at level [l] is at index [2 * (n - l)] and
    univalence at the next index. *)
Definition resize_index (n l : nat) : nat := 2 * (n - l).
Definition ua_index (n l : nat) : nat := S (2 * (n - l)).

(** A variable of a closed type keeps its type after the context is
    extended. *)
Lemma in_ctx_app_closed {Γ n d} Ξ :
  (forall ρ, d⟨ρ⟩ = d) -> in_ctx Γ n d -> in_ctx (Γ ,,, Ξ) (length Ξ + n) d.
Proof.
  intros Hd H; induction Ξ as [|A Ξ IH]; cbn; [exact H|].
  rewrite <- (Hd ↑); now constructor.
Qed.

Lemma in_axioms_UA n l : l <= n -> in_ctx (axioms n) (ua_index n l) (UA l).
Proof.
  unfold ua_index; induction n as [|n IH]; intros Hl; cbn [axioms].
  - assert (l = 0) as -> by lia; cbn.
    refine (eq_rect _ (in_ctx _ _) (in_there _ _ _ _ (in_here _ _)) _ _).
    now rewrite !UA_ren.
  - destruct (Nat.eq_dec l (S n)) as [->|Hne].
    + rewrite Nat.sub_diag; cbn.
      refine (eq_rect _ (in_ctx _ _) (in_there _ _ _ _ (in_here _ _)) _ _).
      now rewrite !UA_ren.
    + replace (S (2 * (S n - l))) with (S (S (S (2 * (n - l))))) by lia.
      refine (eq_rect _ (in_ctx _ _)
        (in_there _ _ _ _ (in_there _ _ _ _ (IH _))) _ _).
      * lia.
      * now rewrite !UA_ren.
Qed.

Lemma in_axioms_Resize n l : l <= n ->
  in_ctx (axioms n) (resize_index n l) (Resize l).
Proof.
  unfold resize_index; induction n as [|n IH]; intros Hl; cbn [axioms].
  - assert (l = 0) as -> by lia; cbn.
    refine (eq_rect _ (in_ctx _ _) (in_here _ _) _ _).
    now rewrite !Resize_ren.
  - destruct (Nat.eq_dec l (S n)) as [->|Hne].
    + rewrite Nat.sub_diag; cbn.
      refine (eq_rect _ (in_ctx _ _) (in_here _ _) _ _).
      now rewrite !Resize_ren.
    + replace (2 * (S n - l)) with (S (S (2 * (n - l)))) by lia.
      refine (eq_rect _ (in_ctx _ _)
        (in_there _ _ _ _ (in_there _ _ _ _ (IH _))) _ _).
      * lia.
      * now rewrite !Resize_ren.
Qed.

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
    destruct D as [n Ξ ->]; cbn; intros Hl HΓ.
    apply ty_var; [exact HΓ|]; apply in_ctx_app_closed; [apply UA_ren|].
    now apply in_axioms_UA.
  Qed.

  Theorem ty_resize_axiom {Γ} (D : D4Context Γ) l : l <= axioms_level D -> [|- Γ] ->
    [Γ |- tRel (length (local_context D) + resize_index (axioms_level D) l) : Resize l].
  Proof.
    destruct D as [n Ξ ->]; cbn; intros Hl HΓ.
    apply ty_var; [exact HΓ|]; apply in_ctx_app_closed; [apply Resize_ren|].
    now apply in_axioms_Resize.
  Qed.

End AxiomVariables.
