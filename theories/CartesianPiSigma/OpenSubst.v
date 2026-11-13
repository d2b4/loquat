(** Substitutions of terms whose values are computable, for the
    fundamental lemma of open terms of C1c: they are stable under
    substitution of dimensions and renaming, extend under a binder of
    any computable type and by a computable term, and a judgment holds
    of its image under an instance of dimensions that satisfies its
    cofibrations followed by a well-typed substitution.

    Source: Written here, following C1b's OpenSubst.v (CartesianPaths),
    whose substitutions extend under the binder of [if]'s motive only, and
    through it Huber, Canonicity for Cubical Type Theory, arXiv
    1607.04156v2, §4, the definition of [Γ ⊨ J] (Definition 4.1, p. 16),
    which quantifies over pairs of substitutions forced equal, [I ⊩ σ = τ :
    Γ]; the substitutions here are single ones, since the predicates are
    unary. The judgments at an instance of dimensions, which restate those
    of C1b's Fundamental.v for C1c's judgments, are in Renaming.v; the
    instances are CartesianInterval's Instances.v. The definition of
    computable substitutions and the proofs of the lemmas on them and at an
    instance and a typed substitution are LibCubical's, taken at this
    rung's row of computable substitutions ([RowOpenSubst.v]) by the
    functor of LibCubical's [OpenSubstRow.v].

    System: CartesianPiSigma. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPiSigma Require Export ReflectionTypes Functionality.
From Loquat.CartesianInterval Require Export Instances.
From Loquat.CartesianPiSigma Require RowOpenSubst.
From Loquat.LibCubical Require OpenSubstRow.
Import ListNotations.

Include Loquat.LibCubical.OpenSubstRow.Make (Loquat.CartesianPiSigma.RowOpenSubst.R).

(** * Examples *)

(** The identity substitution of [[bool]] is computable. *)
Example osub_id_bool : osub var [TBool] [TBool].
Proof.
  assert (HG : wf_ctx [] [TBool]) by (apply C_cons; [apply C_nil | apply W_bool, C_nil]).
  split; [exact HG |]; intros n A Hn; inversion Hn as [? ? | ? ? ? ? Hn']; subst; [| inversion Hn'].
  change (ocomp [TBool] TBool (var 0)); apply reflect_var.
  - apply ocompty_bool; split; [exact HG | split; [now apply W_bool | exact I]].
  - apply T_var; [exact HG | exact (in_here [] TBool)].
Qed.
