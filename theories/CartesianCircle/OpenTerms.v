(** The term clause of C3's fundamental lemma of open terms, rule by
    rule, for the formation of booleans and path types, variables,
    booleans, conversion and systems: computability at every instance
    and computable substitution ([ofund_tm], [ofund_ty]) of the
    conclusion from that of the premises; and the closure of [ofund_tm]
    under equality of terms, which gives the clause for an equality of
    terms from either side. OpenTermsPiSigma.v has the rules of Π, Σ,
    paths and [com], OpenTermsGlue.v those of Glue.

    Source: Written here, following C2's OpenTerms.v (CartesianGlue),
    whose statements and proofs hold unchanged over C3's judgments;
    through it, following C1c's OpenFundamental.v (CartesianPiSigma),
    whose cases of the typing rules these are, and through it Huber,
    Canonicity for Cubical Type Theory, arXiv 1607.04156v2, Theorem 4.3
    (Soundness, p. 17), whose [Γ ⊨ a : A] includes the computability of
    [A] (Remark 4.2 (5), p. 17), and which relates the images under two
    substitutions forced equal (Definition 4.1, p. 16); the clauses
    here are unary, at one computable substitution. The proofs are LibCubical's,
    taken at this rung's row of the term clause ([RowOpenTerms.v]) by
    the functor of LibCubical's [OpenTermsRow.v].

    System: CartesianCircle. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export OpenTypeEqGlue OpenIf.
From Loquat.CartesianCircle Require RowOpenTerms.
From Loquat.LibCubical Require OpenTermsRow.
Import ListNotations.

Include Loquat.LibCubical.OpenTermsRow.Make (Loquat.CartesianCircle.RowOpenTerms.R).

(** * Examples *)

(** [if true then false else true] is computable at [bool] under no
    hypotheses. *)
Example ofund_tm_if_bool : ofund_tm [] [] (tif TBool ttrue tfalse ttrue) TBool.
Proof.
  apply (ofund_tm_if _ _ TBool ttrue); [apply W_bool, C_cons; [apply C_nil | apply W_bool, C_nil] |
    apply ofund_ty_bool | apply ofund_tm_true | apply ofund_tm_false | apply ofund_tm_true].
Qed.
