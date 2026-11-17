(** The first properties of a signature over D5: a well-formed
    signature elaborates to a well-formed context of D5; its last
    constant has its declared type, whether an axiom, an opaque
    constant or a definition; and a definition unfolds: it is
    convertible to its body (δ), at its type.

    Source: Written here, for the signatures of
    MLTTTarget.Signature.Judgments.

    System: MLTTTarget. Layer: specification.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericTyping DeclarativeTyping
  DeclarativeInstances.
From Loquat.MLTTTarget.Signature Require Import Judgments.
Import DeclarativeTypingData.

(** A well-formed signature elaborates to a well-formed context. *)
Lemma wf_sig_ctx {Σ} : WfSig Σ -> [ |-[ de ] sig_ctx Σ ].
Proof.
  induction 1; cbn; [exact connil| | |assumption].
  all: now apply concons.
Qed.

(** The elaboration of a constant's declared type, weakened past it. *)
Lemma shift_up_sig_subst (A : term) (σ : nat -> term) :
  A⟨↑⟩[up_term_term σ] = A[σ]⟨↑⟩.
Proof. now asimpl. Qed.

Lemma shift_scons_sig_subst (A t : term) (σ : nat -> term) :
  A⟨↑⟩[t .: σ] = A[σ].
Proof. now asimpl. Qed.

(** ** The last constant has its declared type *)

Theorem sig_axiom_typed {Σ A} : WfSig (cons (SigAxiom A) Σ) ->
  SigTyping (cons (SigAxiom A) Σ) (tRel 0) A⟨↑⟩.
Proof.
  intros H; pose proof (wf_sig_ctx H) as HΓ; unfold SigTyping; cbn in *.
  rewrite shift_up_sig_subst; now refine (wfVar HΓ (in_here _ _)).
Qed.

Theorem sig_opaque_typed {Σ A t} : WfSig (cons (SigOpaque A t) Σ) ->
  SigTyping (cons (SigOpaque A t) Σ) (tRel 0) A⟨↑⟩.
Proof.
  intros H; pose proof (wf_sig_ctx H) as HΓ; unfold SigTyping; cbn in *.
  rewrite shift_up_sig_subst; now refine (wfVar HΓ (in_here _ _)).
Qed.

Theorem sig_def_typed {Σ A t} : WfSig (cons (SigDef A t) Σ) ->
  SigTyping (cons (SigDef A t) Σ) (tRel 0) A⟨↑⟩.
Proof.
  intros H; inversion H; subst; unfold SigTyping in *; cbn.
  now rewrite shift_scons_sig_subst.
Qed.

(** ** δ: a definition unfolds to its body *)

Theorem sig_delta {Σ A t} : WfSig (cons (SigDef A t) Σ) ->
  SigConvTerm (cons (SigDef A t) Σ) (tRel 0) t⟨↑⟩ A⟨↑⟩.
Proof.
  intros H; inversion H; subst; unfold SigTyping, SigConvTerm in *; cbn.
  rewrite !shift_scons_sig_subst; now apply TermRefl.
Qed.
