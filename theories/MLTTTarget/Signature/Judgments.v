(** A global signature over D5: typed axioms, opaque constants and
    definitions that unfold (δ), declared in order, each checked in the
    signature before it. A constant is named by a de Bruijn index into
    the signature, so a term over a signature is a term of D5, and a
    local context is a signature of axioms. The judgments over a
    signature are D5's judgments of its elaboration: axioms and opaque
    constants become variables of a context of D5, and definitions are
    substituted by their bodies, so that a definition is convertible to
    its body and an opaque constant is not. D5's judgments are
    unchanged.

    Source: Written here. The three kinds of declaration are those of a
    global environment of Rocq's kernel (definitions, opaque constants
    and axioms); their judgments are given by elaboration, not by
    rules of their own (decisions.md, 2026-11-16).

    System: MLTTTarget. Layer: specification.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericTyping DeclarativeTyping
  DeclarativeInstances.
Import DeclarativeTypingData.

(** ** Signatures *)

(** A declaration: an axiom of a type, an opaque constant of a type
    with its body, or a definition of a type with its body. *)
Inductive sig_entry : Type :=
  | SigAxiom (A : term)
  | SigOpaque (A t : term)
  | SigDef (A t : term).

(** A signature, its last declaration first, as a context is. *)
Definition signature := list sig_entry.

(** The declared type of a declaration. *)
Definition entry_type (e : sig_entry) : term :=
  match e with SigAxiom A | SigOpaque A _ | SigDef A _ => A end.

(** ** Elaboration into D5 *)

(** The substitution from the constants of a signature to the terms of
    its elaborated context: an axiom or an opaque constant is a
    variable, a definition its elaborated body. *)
Fixpoint sig_subst (Σ : signature) : nat -> term :=
  match Σ with
  | nil => tRel
  | cons (SigDef _ t) Σ' => scons t[sig_subst Σ'] (sig_subst Σ')
  | cons _ Σ' => up_term_term (sig_subst Σ')
  end.

(** The context of D5 a signature elaborates to: the elaborated types
    of its axioms and opaque constants. *)
Fixpoint sig_ctx (Σ : signature) : context :=
  match Σ with
  | nil => ε
  | cons (SigDef _ _) Σ' => sig_ctx Σ'
  | cons e Σ' => sig_ctx Σ' ,, (entry_type e)[sig_subst Σ']
  end.

(** ** Judgments over a signature *)

Definition SigWfType (Σ : signature) (A : term) : Type :=
  [ sig_ctx Σ |-[ de ] A[sig_subst Σ] ].

Definition SigTyping (Σ : signature) (t A : term) : Type :=
  [ sig_ctx Σ |-[ de ] t[sig_subst Σ] : A[sig_subst Σ] ].

Definition SigConvType (Σ : signature) (A B : term) : Type :=
  [ sig_ctx Σ |-[ de ] A[sig_subst Σ] ≅ B[sig_subst Σ] ].

Definition SigConvTerm (Σ : signature) (t u A : term) : Type :=
  [ sig_ctx Σ |-[ de ] t[sig_subst Σ] ≅ u[sig_subst Σ] : A[sig_subst Σ] ].

(** ** Well-formed signatures *)

(** Each declaration's type is a type, and each body has that type,
    in the signature before it. *)
Inductive WfSig : signature -> Type :=
  | wfSigNil : WfSig nil
  | wfSigAxiom {Σ A} : WfSig Σ -> SigWfType Σ A -> WfSig (cons (SigAxiom A) Σ)
  | wfSigOpaque {Σ A t} : WfSig Σ -> SigWfType Σ A -> SigTyping Σ t A ->
      WfSig (cons (SigOpaque A t) Σ)
  | wfSigDef {Σ A t} : WfSig Σ -> SigWfType Σ A -> SigTyping Σ t A ->
      WfSig (cons (SigDef A t) Σ).
