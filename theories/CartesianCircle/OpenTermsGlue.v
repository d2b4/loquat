(** The term clause of C3's fundamental lemma of open terms for the
    rules of Glue types: computability at every instance and computable
    substitution of a Glue type, of [glue] and of [unglue], from that of
    the premises; with the premises judged under the type's cofibration
    taken to an instance and substitution, under the cofibration's
    instance.

    Source: Written here, following C2's OpenTermsGlue.v
    (CartesianGlue), whose statements and proofs hold unchanged over
    C3's judgments; through it, beside Huber, Canonicity for Cubical
    Type Theory, arXiv 1607.04156v2, Theorem 4.3 (Soundness, p. 17),
    whose [Γ ⊨ J] relates the images under two substitutions forced
    equal (Definition 4.1, p. 16), where the clauses here are unary, at
    one computable substitution, and OpenTerms.v, whose cases these
    complete; each rule is answered by the computability of its former,
    in OpenTypeEqGlue.v and OpenGlueRules.v. The lemmas and their proofs
    are LibCubical's, taken at this rung's row of the term clause for
    Glue types ([RowOpenTermsGlue.v]) by the functor of LibCubical's
    [OpenTermsGlueRow.v].

    System: CartesianCircle. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export OpenTermsPiSigma.
From Loquat.CartesianCircle Require Import IdentityEquiv.
From Loquat.CartesianCircle Require RowOpenTermsGlue.
From Loquat.LibCubical Require OpenTermsGlueRow.
Import ListNotations.

Include Loquat.LibCubical.OpenTermsGlueRow.Make (Loquat.CartesianCircle.RowOpenTermsGlue.R).

(** * Examples *)

(** Ungluing a computable element of the Glue type of [bool] along the
    identity equivalence gives a computable boolean. *)
Example ofund_tm_unglue_id a g :
  ofund_tm [] [] g (TGlue a TBool id_equiv TBool) ->
  ofund_tm [] [] (unglue a id_equiv g) TBool.
Proof.
  destruct (wf_glue_inv _ _ _ _ _ _ (glue_id_typed [] a)) as (_ & _ & Hf).
  exact (ofund_tm_unglue _ _ _ _ _ _ _ Hf).
Qed.
