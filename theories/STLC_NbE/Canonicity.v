(** Canonicity of the simply typed λ-calculus with booleans, read off
    the normal forms that normalization by evaluation computes: every
    closed term of type [TBool] converts to [tru] or to [fls].

    Source: Written here. Canonicity for the typed equality, derived
    from normal forms as in Martin-Löf type theory, following Abel
    (Normalization by Evaluation: Dependent Types and Impredicativity,
    habilitation thesis, LMU Munich, 2013); the canonical forms are
    those of Pierce, Types and Programming Languages, 2002, lemma
    9.3.4, which `STLC/Canonicity.v` derives from evaluation instead.

    System: STLC_NbE. Layer: semantic metatheory.
    Dependencies: STLC.Syntax, STLC.Typing, STLC_NbE.Conversion,
    STLC_NbE.Normal, STLC_NbE.Normalization, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.STLC Require Import Syntax Typing.
From Loquat.STLC_NbE Require Import Conversion Normal Normalization.
Import ListNotations.

(** * No closed neutrals *)

(** A neutral term is headed by a variable, so none is typed in the
    empty context. *)
Lemma no_closed_ne n A : ne_ty [] n A -> False.
Proof.
  induction n as [x | n IH m | n IH m k] in A |- *; inversion 1; subst.
  - destruct x; discriminate.
  - eauto.
  - eauto.
Qed.

(** * Canonicity *)

Theorem canonicity t :
  has_type [] t TBool -> conv [] t tru TBool \/ conv [] t fls TBool.
Proof.
  intros Ht. destruct (normalization _ _ _ Ht) as [m [Hm Hc]].
  inversion Hm; subst; simpl in Hc; auto.
  exfalso. eapply no_closed_ne; eassumption.
Qed.

(** At function type the canonical forms are abstractions, here with a
    normal body. *)
Theorem canonicity_arr t A B :
  has_type [] t (TArr A B) ->
  exists m, nf_ty [A] m B /\ conv [] t (lam A (emb_nf m)) (TArr A B).
Proof.
  intros Ht. destruct (normalization _ _ _ Ht) as [m [Hm Hc]].
  inversion Hm; subst. eexists; split; [eassumption | exact Hc].
Qed.
