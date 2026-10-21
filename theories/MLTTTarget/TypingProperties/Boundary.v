(** Boundary lemmas for the declarative judgments of D5: the type of a
    typed term is well-formed, and the sides of a conversion are
    well-formed or well-typed. D5's logical relation is in [Prop], so
    they are [inhabited] statements.

    Source: Written here, following the corollaries boundary_tm,
    boundary_ty_conv_l and the like of LogRel-Coq (Adjedj,
    Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à la Coq,
    CPP 2024), file theories/TypingProperties/Boundary.v at commit
    9ca549d. LogRel-Coq proves them by induction on derivations, with
    substitution and injectivity of the type constructors; here they
    are escape of the fundamental lemma at the declarative instance,
    since boundaries in [Set] would need injectivity in [Set], which
    the [Prop] relation cannot give.

    The file is D3's MLTTUniverses.TypingProperties.Boundary, unchanged
    but for its imports, which give D5's terms and judgments.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.DeclarativeTyping, MLTTTarget.DeclarativeInstances,
    MLTTTarget.TypingProperties.WeakDeclarativeInstance,
    MLTTTarget.LogicalRelation.Escape,
    MLTTTarget.Validity.Validity, MLTTTarget.Validity.Escape,
    MLTTTarget.Validity.Structural,
    MLTTTarget.Fundamental.Definitions,
    MLTTTarget.Fundamental.Fundamental.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll DeclarativeTyping
  DeclarativeInstances.
From Loquat.MLTTTarget.TypingProperties Require Import
  WeakDeclarativeInstance.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape.
From Loquat.MLTTTarget.Validity Require Import Validity Escape Structural.
From Loquat.MLTTTarget.Fundamental Require Import Definitions Fundamental.

Import DeclarativeTypingData WeakDeclarativeTypingProperties
  WeakDeclarativeTypingData.

Lemma boundary_ty_conv {Γ A B} :
  [Γ |- A ≅ B] -> inhabited (TypeConvWf Γ A B).
Proof.
  intros h.
  destruct (Fundamental (H := DeclarativeTypingProperties))
    as (_ & _ & _ & hfund & _).
  destruct (hfund _ _ _ h) as [l hv]; exact (VTyEq_escape hv).
Qed.

Lemma boundary_tm_conv {Γ A t u} :
  [Γ |- t ≅ u : A] -> inhabited (TermConvWf Γ A t u).
Proof.
  intros h.
  destruct (Fundamental (H := DeclarativeTypingProperties))
    as (_ & _ & _ & _ & hfund).
  destruct (hfund _ _ _ _ h) as [l hv]; exact (VTmEq_escape hv).
Qed.

Corollary boundary_ty_conv_l {Γ A B} : [Γ |- A ≅ B] -> inhabited ([Γ |- A]).
Proof. intros [[]]%boundary_ty_conv; now constructor. Qed.

Corollary boundary_ty_conv_r {Γ A B} : [Γ |- A ≅ B] -> inhabited ([Γ |- B]).
Proof. intros [[]]%boundary_ty_conv; now constructor. Qed.

Corollary boundary_tm_conv_l {Γ A t u} :
  [Γ |- t ≅ u : A] -> inhabited ([Γ |- t : A]).
Proof. intros [[]]%boundary_tm_conv; now constructor. Qed.

Corollary boundary_tm_conv_r {Γ A t u} :
  [Γ |- t ≅ u : A] -> inhabited ([Γ |- u : A]).
Proof. intros [[]]%boundary_tm_conv; now constructor. Qed.

(** The type of a typed term, or of a conversion, is well-formed. *)
Lemma boundary_tm_conv_ty {Γ A t u} :
  [Γ |- t ≅ u : A] -> inhabited ([Γ |- A]).
Proof.
  intros h.
  destruct (Fundamental (H := DeclarativeTypingProperties))
    as (_ & _ & _ & _ & hfund).
  destruct (hfund _ _ _ _ h) as [l hv].
  destruct (VTyEq_escape (VTmEq_ty hv)) as [[]]; now constructor.
Qed.

Corollary boundary_tm {Γ A t} : [Γ |- t : A] -> inhabited ([Γ |- A]).
Proof. intros h; exact (boundary_tm_conv_ty (TermRefl h)). Qed.
