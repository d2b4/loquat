(** The term clause of C3's fundamental lemma of open terms for the
    rules of Π, Σ and path types and of [com]: computability at every
    instance and computable substitution ([ofund_tm]) of the
    conclusion from that of the premises.

    Source: Written here, following C2's OpenTermsPiSigma.v
    (CartesianGlue), whose statements and proofs hold unchanged over
    C3's judgments; through it, following C1c's OpenFundamental.v
    (CartesianPiSigma), whose cases of these rules these are, and
    through it Huber, Canonicity for Cubical Type Theory, arXiv
    1607.04156v2, Theorem 4.3 (Soundness, p. 17), whose [Γ ⊨ J]
    relates the images under two substitutions forced equal
    (Definition 4.1, p. 16), where the clauses here are unary, at one
    computable substitution; OpenTerms.v.
    The proofs are LibCubical's, taken at this rung's row of the
    term clause for these rules ([RowOpenTermsPiSigma.v]) by the
    functor of LibCubical's [OpenTermsPiSigmaRow.v].

    System: CartesianCircle. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export OpenTerms OpenKanGlue.
From Loquat.CartesianCircle Require RowOpenTermsPiSigma.
From Loquat.LibCubical Require OpenTermsPiSigmaRow.
Import ListNotations.

Include Loquat.LibCubical.OpenTermsPiSigmaRow.Make (Loquat.CartesianCircle.RowOpenTermsPiSigma.R).

(** * Examples *)

(** [λ x. x] is computable at [bool → bool] under no hypotheses. *)
Example ofund_tm_id_bool : ofund_tm [] [] (lam (var 0)) (TPi TBool TBool).
Proof.
  assert (HB : wf_ty [] [] TBool) by apply W_bool, C_nil.
  assert (HG : wf_ctx [] [TBool]) by (apply C_cons; [apply C_nil | exact HB]).
  apply ofund_tm_lam; [exact HB | apply T_var; [exact HG | constructor] | apply ofund_ty_bool |].
  apply ofund_tm_var; [constructor | apply ofund_ty_bool].
Qed.
