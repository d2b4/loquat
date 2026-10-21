(** Weak-head normalisation for D5: every well-formed type and every
    well-typed term reduces to a weak-head normal form, and so do both
    sides of a conversion. D5's logical relation is in [Prop], so they
    are [inhabited] statements.

    Source: Written here, following the corollaries _tm_norm and
    _ty_norm of LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard, Pédrot
    and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/LogRelConsequences.v at commit 9ca549d.
    LogRel-Coq reads them off the fundamental lemma at an instance
    whose conversion is normalisation; here they are read off the
    relation at the declarative instance
    (MLTTTarget.LogicalRelation.Normalising). The instance whose
    conversion is "both sides normalise" fails for D5: its convty_el
    would need the decoding of every normalising term to normalise, and
    tEl tZero does not.

    The file is D3's MLTTUniverses.TypingProperties.Normalisation,
    unchanged but for its imports, which give D5's terms and judgments.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.DeclarativeTyping, MLTTTarget.DeclarativeInstances,
    MLTTTarget.TypingProperties.WeakDeclarativeInstance,
    MLTTTarget.TypingProperties.NormalisationDefinition,
    MLTTTarget.LogicalRelation.Normalising,
    MLTTTarget.Validity.Validity, MLTTTarget.Validity.Escape,
    MLTTTarget.Fundamental.Definitions,
    MLTTTarget.Fundamental.Fundamental.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll DeclarativeTyping
  DeclarativeInstances.
From Loquat.MLTTTarget.TypingProperties Require Import
  WeakDeclarativeInstance NormalisationDefinition.
From Loquat.MLTTTarget.LogicalRelation Require Import Normalising.
From Loquat.MLTTTarget.Validity Require Import Validity Escape.
From Loquat.MLTTTarget.Fundamental Require Import Definitions Fundamental.

Import DeclarativeTypingData WeakDeclarativeTypingProperties
  WeakDeclarativeTypingData.

(** Both sides of a conversion normalise. *)

Theorem ty_conv_norm {Γ A B} :
  [Γ |- A ≅ B] -> inhabited (normalising A × normalising B).
Proof.
  intros h.
  destruct (Fundamental (H := DeclarativeTypingProperties))
    as (_ & _ & _ & hfund & _).
  destruct (hfund _ _ _ h) as [l hv]; exact (RedTyEq_norm (VTyEq_RedTyEq hv)).
Qed.

Theorem tm_conv_norm {Γ A t u} :
  [Γ |- t ≅ u : A] -> inhabited (normalising t × normalising u).
Proof.
  intros h.
  destruct (Fundamental (H := DeclarativeTypingProperties))
    as (_ & _ & _ & _ & hfund).
  destruct (hfund _ _ _ _ h) as [l hv]; exact (RedTmEq_norm (VTmEq_RedTmEq hv)).
Qed.

(** So well-formed types and well-typed terms normalise. *)

Corollary ty_norm {Γ A} : [Γ |- A] -> inhabited (normalising A).
Proof.
  intros h; destruct (ty_conv_norm (TypeRefl h)) as [[n _]]; exact (inhabits n).
Qed.

Corollary tm_norm {Γ A t} : [Γ |- t : A] -> inhabited (normalising t).
Proof.
  intros h; destruct (tm_conv_norm (TermRefl h)) as [[n _]]; exact (inhabits n).
Qed.
