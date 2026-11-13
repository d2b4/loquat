(** Substitutions of terms whose values are computable, for the
    fundamental lemma of open terms of C3: they are stable under
    substitution of dimensions and renaming, extend under a binder of
    any computable type and by a computable term, and a judgment holds
    of its image under an instance of dimensions that satisfies its
    cofibrations followed by a well-typed substitution.

    Source: Written here, following C2's OpenSubst.v (CartesianGlue), and
    through it C1c's OpenSubst.v (CartesianPiSigma), whose definitions and
    proofs hold unchanged over C3's judgments, and Huber, Canonicity for
    Cubical Type Theory, arXiv 1607.04156v2, §4, the definition of [Γ ⊨ J]
    (Definition 4.1, p. 16), which quantifies over pairs of substitutions
    forced equal, [I ⊩ σ = τ : Γ]; the substitutions here are single ones,
    since the predicates are unary. The judgments at an instance of
    dimensions alone are in Restriction.v. The definition of computable
    substitutions and the proofs of the lemmas on them and at an instance
    and a typed substitution are LibCubical's, taken at this rung's row of
    computable substitutions ([RowOpenSubst.v]) by the functor of
    LibCubical's [OpenSubstRow.v].

    System: CartesianCircle. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export ReflectionTypes Functionality.
From Loquat.CartesianCircle Require RowOpenSubst.
From Loquat.LibCubical Require OpenSubstRow.
Import ListNotations.

Include Loquat.LibCubical.OpenSubstRow.Make (Loquat.CartesianCircle.RowOpenSubst.R).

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
