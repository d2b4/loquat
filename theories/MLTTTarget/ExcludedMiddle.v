(** Excluded middle for propositions as a type of D5, and the context
    that assumes univalence and excluded middle at each level, without
    resizing (part (m1) of docs/plans/d5-lem.md): [LEM l], for each code
    [A] of the universe of level [l] whose decoding is a proposition,
    [El A + (El A → Empty)]; the context [lem_axioms n], with univalence
    and excluded middle at each level up to [n], lowest level first,
    well formed; and, in every well-formed context extending it,
    univalence and excluded middle at each level up to its bound,
    variables of their types. D5's judgments are unchanged: the axioms
    are variables of the context, as univalence and resizing are in
    MLTTTarget.Axioms and function extensionality in MLTTTarget.Funext.

    Source: Written here, following the HoTT book (Univalent Foundations
    Program, Homotopy Type Theory: Univalent Foundations of Mathematics,
    first edition, the online build held here), §3.4, (3.4.1) (p. 113),
    the law of excluded middle for mere propositions, over Tarski
    universes at one level, in the form the owner's request of
    2026-11-16 states (docs/process/decisions.md); the context as
    LibLogRel.FunextAxiom's and LibLogRel.UnivalenceAxiomsWeakening's
    for function extensionality and for univalence with resizing.

    System: MLTTTarget. Layer: specification.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Stdlib Require Import PeanoNat Lia.
From Loquat.MLTTTarget Require Import GenericTyping GenericTypingProperties
  GenericTypingBundle Axioms AxiomsTyping AxiomsWeakening.
From Loquat.LibLogRel Require UnivalenceAxiomsTyping UnivalenceAxiomsWeakening.

(** ** The type and the context *)

(** [Π (A : U l), isProp (El A) → El A + (El A → Empty)]. *)
Definition LEM (l : nat) : term :=
  tProd (U l)
    (tProd (isProp (tEl (tRel 0))) (tSum (tEl (tRel 1)) (tProd (tEl (tRel 1)) tEmpty))).

(** The context that assumes univalence and excluded middle for every
    level up to [n], lowest level first, univalence before excluded
    middle at each level. *)
Fixpoint lem_axioms (n : nat) : context :=
  match n with
  | 0 => ε ,, UA 0 ,, LEM 0
  | S m => lem_axioms m ,, UA (S m) ,, LEM (S m)
  end.

(** A context with univalence and excluded middle extends
    [lem_axioms n] for some [n]. *)
Record LemContext (Γ : context) : Type := {
  lem_level : nat ;
  lem_local : context ;
  extends_lem : Γ = lem_axioms lem_level ,,, lem_local
}.

Arguments lem_level {Γ}.
Arguments lem_local {Γ}.
Arguments extends_lem {Γ}.

Definition lem_axioms_LemContext n : LemContext (lem_axioms n) :=
  {| lem_level := n ; lem_local := ε ; extends_lem := eq_refl |}.

Definition LemContext_cons {Γ} (A : term) (H : LemContext Γ) : LemContext (Γ ,, A) :=
  {| lem_level := lem_level H ;
     lem_local := lem_local H ,, A ;
     extends_lem := f_equal (cons A) (extends_lem H) |}.

(** In [lem_axioms n], excluded middle at level [l] is at index
    [2 * (n - l)] and univalence at the next, [ua_index n l], as
    resizing and univalence are in [axioms n]. *)
Definition lem_index (n l : nat) : nat := 2 * (n - l).

(** Excluded middle is closed: renaming leaves it unchanged. *)
Lemma LEM_ren l ρ : (LEM l)⟨ρ⟩ = LEM l.
Proof. reflexivity. Qed.

(** ** Where the axioms are *)

Lemma in_lem_axioms_UA n l : l <= n -> in_ctx (lem_axioms n) (ua_index n l) (UA l).
Proof.
  unfold ua_index, UnivalenceAxiomsWeakening.ua_index; induction n as [|n IH]; intros Hl;
    cbn [lem_axioms].
  - assert (l = 0) as -> by lia; cbn.
    refine (eq_rect _ (in_ctx _ _) (in_there _ _ _ _ (in_here _ _)) _ _).
    now rewrite !UA_ren.
  - destruct (Nat.eq_dec l (S n)) as [->|Hne].
    + rewrite Nat.sub_diag; cbn.
      refine (eq_rect _ (in_ctx _ _) (in_there _ _ _ _ (in_here _ _)) _ _).
      now rewrite !UA_ren.
    + replace (S (2 * (S n - l))) with (S (S (S (2 * (n - l))))) by lia.
      refine (eq_rect _ (in_ctx _ _) (in_there _ _ _ _ (in_there _ _ _ _ (IH _))) _ _).
      * lia.
      * now rewrite !UA_ren.
Qed.

Lemma in_lem_axioms_LEM n l : l <= n -> in_ctx (lem_axioms n) (lem_index n l) (LEM l).
Proof.
  unfold lem_index; induction n as [|n IH]; intros Hl; cbn [lem_axioms].
  - assert (l = 0) as -> by lia; cbn.
    refine (eq_rect _ (in_ctx _ _) (in_here _ _) _ _).
    now rewrite !LEM_ren.
  - destruct (Nat.eq_dec l (S n)) as [->|Hne].
    + rewrite Nat.sub_diag; cbn.
      refine (eq_rect _ (in_ctx _ _) (in_here _ _) _ _).
      now rewrite !LEM_ren.
    + replace (2 * (S n - l)) with (S (S (2 * (n - l)))) by lia.
      refine (eq_rect _ (in_ctx _ _) (in_there _ _ _ _ (in_there _ _ _ _ (IH _))) _ _).
      * lia.
      * now rewrite !LEM_ren.
Qed.

(** ** Typing *)

Section LemTyping.
  Context `{ta : tag}
  `{!WfContext ta} `{!WfType ta} `{!Typing ta}
  `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
  `{!RedType ta} `{!RedTerm ta}
  `{!WfContextProperties} `{!WfTypeBaseProperties ta} `{!WfTypeProperties ta}
  `{!WfTypeLevelProperties ta} `{!WfTypeSumProperties ta}
  `{!TypingBaseProperties ta} `{!TypingProperties ta}
  `{!TypingLevelProperties ta} `{!TypingSumProperties ta} `{!ConvTypeBaseProperties ta}
  `{!ConvTypeProperties ta} `{!ConvTypeLevelProperties ta} `{!ConvTypeSumProperties ta}
  `{!ConvTermBaseProperties ta} `{!ConvTermProperties ta}
  `{!ConvTermLevelProperties ta} `{!ConvTermSumProperties ta}
  `{!ConvNeuBaseProperties ta} `{!ConvNeuProperties ta} `{!ConvNeuLevelProperties ta}
  `{!RedTypeProperties ta} `{!RedTypeElProperties ta}
  `{!RedTermBaseProperties ta} `{!RedTermProperties ta} `{!RedTermLevelProperties ta}.

  Lemma wft_LEM {Γ} l : [|- Γ] -> [Γ |- LEM l].
  Proof.
    intros HΓ; unfold LEM.
    assert [Γ |- U l] as HU by now apply wft_U.
    assert [|- Γ ,, U l] as HΓ0 by now apply wfc_cons.
    assert [Γ ,, U l |- tEl (tRel 0)] as HA0.
    { apply (wft_el (l := l)), ty_var; [exact HΓ0 | exact (in_here _ (U l))]. }
    assert [Γ ,, U l |- isProp (tEl (tRel 0))] as HP.
    { apply UnivalenceAxiomsTyping.wft_isProp; exact HA0. }
    assert [|- Γ ,, U l ,, isProp (tEl (tRel 0))] as HΓ1 by now apply wfc_cons.
    assert [Γ ,, U l ,, isProp (tEl (tRel 0)) |- tEl (tRel 1)] as HA1.
    { apply (wft_el (l := l)), ty_var; [exact HΓ1 |].
      exact (in_there _ (U l) _ _ (in_here _ (U l))). }
    apply wft_prod; [exact HU |]; apply wft_prod; [exact HP |].
    apply wft_sum; [exact HA1 |]; apply wft_prod; [exact HA1 |].
    apply wft_empty, wfc_cons; [exact HΓ1 | exact HA1].
  Qed.

  Lemma wfc_lem_axioms n : [|- lem_axioms n].
  Proof.
    induction n as [|n IH]; cbn.
    - apply wfc_cons; [apply wfc_cons; [apply wfc_nil | apply wft_UA, wfc_nil] |].
      apply wft_LEM, wfc_cons; [apply wfc_nil | apply wft_UA, wfc_nil].
    - assert [|- lem_axioms n ,, UA (S n)] by (apply wfc_cons; [exact IH | now apply wft_UA]).
      apply wfc_cons; [assumption | now apply wft_LEM].
  Qed.

  (** In every well-formed context extending [lem_axioms n], univalence
      and excluded middle at each level up to [n] are variables of their
      types. *)
  Theorem ty_lem_ua_axiom {Γ} (D : LemContext Γ) l : l <= lem_level D -> [|- Γ] ->
    [Γ |- tRel (length (lem_local D) + ua_index (lem_level D) l) : UA l].
  Proof.
    destruct D as [n Ξ ->]; cbn; intros Hl HΓ.
    apply ty_var; [exact HΓ |]; apply UnivalenceAxiomsWeakening.in_ctx_app_closed;
      [apply UA_ren | now apply in_lem_axioms_UA].
  Qed.

  Theorem ty_lem_axiom {Γ} (D : LemContext Γ) l : l <= lem_level D -> [|- Γ] ->
    [Γ |- tRel (length (lem_local D) + lem_index (lem_level D) l) : LEM l].
  Proof.
    destruct D as [n Ξ ->]; cbn; intros Hl HΓ.
    apply ty_var; [exact HΓ |]; apply UnivalenceAxiomsWeakening.in_ctx_app_closed;
      [apply LEM_ren | now apply in_lem_axioms_LEM].
  Qed.

End LemTyping.
