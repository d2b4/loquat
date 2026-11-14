(** Judgments of C3 glued from the prime faces of their hypotheses. A
    list of cofibrations is prime when it is consistent and entails a
    side of each disjunction it entails (CartesianInterval's
    [cof_prime]); each consistent face of the hypotheses, the
    equations of one choice from each of their normal forms, is prime
    (CartesianInterval's Pointed.v). So a judgment closed under case splits on a
    disjunction holds under any hypotheses once it holds under each
    prime list below them, as equality of types does. Part (d8a) of C3's Dec (docs/plans/c3-dec.md): the
    checker reads the heads of types under any hypotheses
    (HypInversion.v), where Glue types make the head of a type depend
    on the face.

    Source: Written here, following C2's Primes.v (CartesianGlue),
    unchanged but for its imports; after Huber, Canonicity for
    Cubical Type Theory, arXiv 1607.04156v2, Remark 4.18 (p. 23),
    whose faces and unifiers Restriction.v builds.
    The remark ranges over the irreducible faces α ≤ φ and their
    substitutions ᾱ, from the observation before it; prime lists, and
    the test of hypotheses that entail one face, are written here,
    the paper naming neither.

    The gluing is CartesianInterval's (Pointed.v), and the proof
    LibCubical's, taken at this rung's row ([RowPrimes.v]) by the
    functor of LibCubical's [PrimesRow.v].

    System: CartesianCircle. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianInterval Require Export Pointed.
From Loquat.CartesianCircle Require RowPrimes.
From Loquat.LibCubical Require PrimesRow.

Include Loquat.LibCubical.PrimesRow.Make (Loquat.CartesianCircle.RowPrimes.R).
