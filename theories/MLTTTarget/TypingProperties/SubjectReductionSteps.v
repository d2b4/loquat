(** Subject reduction for D5, many steps: a well-typed term is
    convertible to every term it weak-head reduces to, and so
    typed-reduces to it, and likewise for types, from the one-step
    cases of MLTTTarget.TypingProperties.SubjectReduction. D5's logical
    relation is in [Prop], so the conversions are [inhabited]
    statements.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/TypeInjectivityConsequences.v at commit
    9ca549d, its section SubjectReduction.

    The file is the end of D3's
    MLTTUniverses.TypingProperties.SubjectReduction, from its section
    on many steps, unchanged.

    System: MLTTTarget. Layer: syntactic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.DeclarativeTyping, MLTTTarget.DeclarativeInstances,
    MLTTTarget.TypingProperties.WeakDeclarativeInstance,
    MLTTTarget.TypingProperties.Boundary,
    MLTTTarget.TypingProperties.SubjectReduction.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll DeclarativeTyping
  DeclarativeInstances.
From Loquat.MLTTTarget.TypingProperties Require Import
  WeakDeclarativeInstance Boundary SubjectReduction.

Import DeclarativeTypingData WeakDeclarativeTypingProperties.

(** ** Many steps *)

(** A well-typed term typed-reduces to every term it reduces to, and a
    well-formed type to every type it reduces to. *)
Theorem subject_reduction {Γ t t' A} :
  [Γ |- t : A] -> [t ⤳* t'] -> inhabited ([Γ |- t ⤳* t' : A]).
Proof.
  intros Hty Hr.
  enough (h : inhabited ([Γ |- t ≅ t' : A]))
    by (destruct h as [h]; constructor; now constructor).
  induction Hr in Hty |- *.
  - constructor; now eapply TermRefl.
  - destruct (subject_reduction_one Hty o) as [h1].
    destruct (boundary_tm_conv_r h1) as [ht].
    destruct (IHHr ht) as [h2].
    constructor; now eapply TermTrans.
Qed.

Theorem subject_reduction_type {Γ A A'} :
  [Γ |- A] -> [A ⤳* A'] -> inhabited ([Γ |- A ⤳* A']).
Proof.
  intros Hty Hr.
  enough (h : inhabited ([Γ |- A ≅ A']))
    by (destruct h as [h]; constructor; now constructor).
  induction Hr in Hty |- *.
  - constructor; now eapply TypeRefl.
  - destruct (subject_reduction_one_type Hty o) as [h1].
    destruct (boundary_ty_conv_r h1) as [hA].
    destruct (IHHr hA) as [h2].
    constructor; now eapply TypeTrans.
Qed.

(** The reduct of a well-typed term is well-typed, and so is the reduct
    of a well-formed type. *)
Corollary subject_reduction_raw {Γ t t' A} :
  [Γ |- t : A] -> [t ⤳* t'] -> inhabited ([Γ |- t' : A]).
Proof.
  intros Hty Hr; destruct (subject_reduction Hty Hr) as [[_ _ h]].
  exact (boundary_tm_conv_r h).
Qed.

Corollary subject_reduction_raw_ty {Γ A A'} :
  [Γ |- A] -> [A ⤳* A'] -> inhabited ([Γ |- A']).
Proof.
  intros Hty Hr; destruct (subject_reduction_type Hty Hr) as [[_ _ h]].
  exact (boundary_ty_conv_r h).
Qed.

(** For example, the decoding of the code of natural numbers. *)
Example subject_reduction_el_nat {Γ l} :
  [|- Γ] -> inhabited ([Γ |- tEl (cNat l) ⤳* tNat]).
Proof.
  intros wfΓ; eapply subject_reduction_type.
  - eapply wfTypeEl; now eapply wfTermcNat.
  - eapply redSuccAlg; [exact elNat|exact redIdAlg].
Qed.
