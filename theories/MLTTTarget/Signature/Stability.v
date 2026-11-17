(** Stability of the judgments over a signature of D5: they stay
    derivable when the signature is extended by a well-formed
    declaration (weakening); every constant of a well-formed signature
    has its declared type; and an axiom may be instantiated by a term of
    its type, or replaced by a definition with that term as its body.
    Each is a property of D5 carried through the elaboration: weakening
    by D5's weakening or, past a definition, by computation, and the
    last two by D5's substitution of one term.

    Source: Written here, for the signatures of
    MLTTTarget.Signature.Judgments.

    System: MLTTTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericTyping DeclarativeTyping
  DeclarativeInstances.
From Loquat.MLTTTarget.TypingProperties Require Import DeclarativeProperties
  WeakDeclarativeInstance Substitution.
From Loquat.MLTTTarget.Signature Require Import Judgments Properties.
Import DeclarativeTypingData WeakDeclarativeTypingProperties.

(** ** Weakening *)

(** D5's weakening by one type, for the four judgments. *)
Lemma wk_shift_all {Γ B} : [|-[de] Γ ,, B] ->
  (forall A, [Γ |-[de] A] -> [Γ ,, B |-[de] A⟨↑⟩]) ×
  (forall t A, [Γ |-[de] t : A] -> [Γ ,, B |-[de] t⟨↑⟩ : A⟨↑⟩]) ×
  (forall A A', [Γ |-[de] A ≅ A'] -> [Γ ,, B |-[de] A⟨↑⟩ ≅ A'⟨↑⟩]) ×
  (forall t u A, [Γ |-[de] t ≅ u : A] -> [Γ ,, B |-[de] t⟨↑⟩ ≅ u⟨↑⟩ : A⟨↑⟩]).
Proof.
  intros HΓB; repeat split; intros.
  all: rewrite <- ?(wk1_ren_on Γ B).
  all: now apply typing_wk.
Qed.

(** A judgment over a signature holds, shifted, over the signature
    extended by a well-formed declaration: past an axiom or an opaque
    constant by D5's weakening, past a definition by computation, its
    elaboration being unchanged. *)
Theorem sig_wk {Σ e} : WfSig (cons e Σ) ->
  (forall A, SigWfType Σ A -> SigWfType (cons e Σ) A⟨↑⟩) ×
  (forall t A, SigTyping Σ t A -> SigTyping (cons e Σ) t⟨↑⟩ A⟨↑⟩) ×
  (forall A A', SigConvType Σ A A' -> SigConvType (cons e Σ) A⟨↑⟩ A'⟨↑⟩) ×
  (forall t u A, SigConvTerm Σ t u A -> SigConvTerm (cons e Σ) t⟨↑⟩ u⟨↑⟩ A⟨↑⟩).
Proof.
  intros H; pose proof (wf_sig_ctx H) as HΓ.
  unfold SigWfType, SigTyping, SigConvType, SigConvTerm.
  destruct e; cbn in HΓ |- *; repeat split; intros.
  all: rewrite ?shift_up_sig_subst, ?shift_scons_sig_subst.
  all: first [assumption | now apply (wk_shift_all HΓ)].
Qed.

(** ** Every constant has its declared type *)

(** The constant [n] of a signature and its declared type, shifted
    past the declarations after it. *)
Inductive in_sig : signature -> nat -> term -> Type :=
  | in_sig_here e Σ : in_sig (cons e Σ) 0 (entry_type e)⟨↑⟩
  | in_sig_there e Σ n A : in_sig Σ n A -> in_sig (cons e Σ) (S n) A⟨↑⟩.

Lemma WfSig_tail {Σ e} : WfSig (cons e Σ) -> WfSig Σ.
Proof. now inversion 1. Qed.

Theorem sig_const_typed {Σ n A} : WfSig Σ -> in_sig Σ n A -> SigTyping Σ (tRel n) A.
Proof.
  intros HΣ Hin; induction Hin as [e Σ|e Σ n A Hin IH].
  - destruct e; cbn;
      [apply sig_axiom_typed | apply sig_opaque_typed | apply sig_def_typed]; exact HΣ.
  - exact (fst (snd (sig_wk HΣ)) _ _ (IH (WfSig_tail HΣ))).
Qed.

(** ** Instantiating an axiom *)

Lemma up_inst_sig_subst (X u : term) (σ : nat -> term) :
  X[up_term_term σ][(u[σ])..] = X[u..][σ].
Proof. now asimpl. Qed.

Lemma up_def_sig_subst (X u : term) (σ : nat -> term) :
  X[up_term_term σ][(u[σ])..] = X[u[σ] .: σ].
Proof. now asimpl. Qed.

(** The last axiom of a signature may be instantiated by a term of its
    type: the judgments hold of the instances, over the signature
    before it. *)
Theorem sig_inst {Σ A u} : SigTyping Σ u A ->
  (forall B, SigWfType (cons (SigAxiom A) Σ) B -> SigWfType Σ B[u..]) ×
  (forall t B, SigTyping (cons (SigAxiom A) Σ) t B -> SigTyping Σ t[u..] B[u..]) ×
  (forall B B', SigConvType (cons (SigAxiom A) Σ) B B' -> SigConvType Σ B[u..] B'[u..]) ×
  (forall t t' B, SigConvTerm (cons (SigAxiom A) Σ) t t' B ->
    SigConvTerm Σ t[u..] t'[u..] B[u..]).
Proof.
  unfold SigWfType, SigTyping, SigConvType, SigConvTerm; cbn.
  intros Hu; destruct (typing_subst1 _ _ _ Hu) as (Hty & Htm & Hcty & Hctm).
  repeat split; intros; rewrite <- !up_inst_sig_subst; auto.
Qed.

(** The last axiom of a signature may be replaced by a definition of
    its type: the judgments stay, the constant now unfolding. *)
Theorem sig_axiom_def {Σ A u} : SigTyping Σ u A ->
  (forall B, SigWfType (cons (SigAxiom A) Σ) B -> SigWfType (cons (SigDef A u) Σ) B) ×
  (forall t B, SigTyping (cons (SigAxiom A) Σ) t B -> SigTyping (cons (SigDef A u) Σ) t B) ×
  (forall B B', SigConvType (cons (SigAxiom A) Σ) B B' ->
    SigConvType (cons (SigDef A u) Σ) B B') ×
  (forall t t' B, SigConvTerm (cons (SigAxiom A) Σ) t t' B ->
    SigConvTerm (cons (SigDef A u) Σ) t t' B).
Proof.
  unfold SigWfType, SigTyping, SigConvType, SigConvTerm; cbn.
  intros Hu; destruct (typing_subst1 _ _ _ Hu) as (Hty & Htm & Hcty & Hctm).
  repeat split; intros; rewrite <- !up_def_sig_subst; auto.
Qed.
