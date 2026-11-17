(** Subject reduction over a signature of D5: a term over a signature
    is convertible, at its type, to every term it reduces to, δ-steps
    included, and a type to every type it reduces to; so the reducts
    are well-typed. Each is D5's subject reduction, applied to the
    elaboration of the reduction sequence
    (MLTTTarget.Signature.Reduction).

    Source: Written here, for the signatures of
    MLTTTarget.Signature.Judgments.

    System: MLTTTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll DeclarativeTyping
  DeclarativeInstances.
From Loquat.MLTTTarget.TypingProperties Require Import
  WeakDeclarativeInstance Boundary SubjectReductionSteps.
From Loquat.MLTTTarget.Signature Require Import Judgments Reduction.
Import DeclarativeTypingData WeakDeclarativeTypingProperties.

(** ** Terms *)

Theorem sig_subject_reduction {Σ t u A} :
  SigTyping Σ t A -> SigRedStar Σ t u -> inhabited (SigConvTerm Σ t u A).
Proof.
  unfold SigTyping, SigConvTerm; intros Ht Hr.
  destruct (subject_reduction Ht (sig_red_star_elab Hr)) as [[_ _ h]].
  now constructor.
Qed.

Corollary sig_subject_reduction_raw {Σ t u A} :
  SigTyping Σ t A -> SigRedStar Σ t u -> inhabited (SigTyping Σ u A).
Proof.
  intros Ht Hr; destruct (sig_subject_reduction Ht Hr) as [h].
  exact (boundary_tm_conv_r h).
Qed.

(** ** Types *)

Theorem sig_subject_reduction_type {Σ A B} :
  SigWfType Σ A -> SigRedStar Σ A B -> inhabited (SigConvType Σ A B).
Proof.
  unfold SigWfType, SigConvType; intros HA Hr.
  destruct (subject_reduction_type HA (sig_red_star_elab Hr)) as [[_ _ h]].
  now constructor.
Qed.

Corollary sig_subject_reduction_raw_ty {Σ A B} :
  SigWfType Σ A -> SigRedStar Σ A B -> inhabited (SigWfType Σ B).
Proof.
  intros HA Hr; destruct (sig_subject_reduction_type HA Hr) as [h].
  exact (boundary_ty_conv_r h).
Qed.
