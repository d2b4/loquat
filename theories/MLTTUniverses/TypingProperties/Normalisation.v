(** Weak-head normalisation for D3: every well-formed type and every
    well-typed term reduces to a weak-head normal form, and so do both
    sides of a conversion. D3's logical relation is in [Prop], so they
    are [inhabited] statements.

    Source: Written here, following the corollaries _tm_norm and
    _ty_norm of LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard, Pédrot
    and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/LogRelConsequences.v at commit 9ca549d.
    LogRel-Coq reads them off the fundamental lemma at an instance
    whose conversion is normalisation; here they are read off the
    relation at the declarative instance
    (MLTTUniverses.LogicalRelation.Normalising). The instance whose
    conversion is "both sides normalise" fails for D3: its convty_el
    would need the decoding of every normalising term to normalise, and
    tEl tZero does not.

    System: MLTTUniverses. Layer: semantic metatheory.
    Dependencies: MLTTUniverses.Syntax.All, MLTTUniverses.GenericAll,
    MLTTUniverses.DeclarativeTyping, MLTTUniverses.DeclarativeInstances,
    MLTTUniverses.TypingProperties.WeakDeclarativeInstance,
    MLTTUniverses.TypingProperties.NormalisationDefinition,
    MLTTUniverses.LogicalRelation.Normalising,
    MLTTUniverses.Validity.Validity, MLTTUniverses.Validity.Escape,
    MLTTUniverses.Fundamental.Definitions,
    MLTTUniverses.Fundamental.Fundamental.

    License: MIT. *)

From Loquat.MLTTUniverses.Syntax Require Import All.
From Loquat.MLTTUniverses Require Import GenericAll DeclarativeTyping
  DeclarativeInstances.
From Loquat.MLTTUniverses.TypingProperties Require Import
  WeakDeclarativeInstance NormalisationDefinition.
From Loquat.MLTTUniverses.LogicalRelation Require Import Normalising.
From Loquat.MLTTUniverses.Validity Require Import Validity Escape.
From Loquat.MLTTUniverses.Fundamental Require Import Definitions Fundamental.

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
