(** Laws of the instances of C3's types and terms, a substitution of
    dimensions followed by one of terms: pointwise equal substitutions
    extended by one term, and an instance renamed, substituted or
    instantiated again is an instance at the composite substitutions.
    The glued validity of a line (GluingValid.v) is stated at such
    instances.

    Source: Written here. The laws and their proofs are LibCubical's,
    taken at this rung's row of instances ([RowSubstInstances.v]) by the
    functor of LibCubical's [SubstInstancesRow.v], whose header credits
    the composition laws they follow (Angiuli et al., MSCS 2021, §2.6,
    and the σ-calculus of Abadi, Cardelli, Curien and Lévy). C2's and
    C1c's SubstInstances.v (CartesianGlue, CartesianPiSigma) held the
    same laws, written first.

    System: CartesianCircle. Layer: syntax.

    License: MIT. *)

From Loquat.CartesianCircle Require Export SubstLaws.
From Loquat.CartesianCircle Require RowSubstInstances.
From Loquat.LibCubical Require SubstInstancesRow.

Include Loquat.LibCubical.SubstInstancesRow.Make (Loquat.CartesianCircle.RowSubstInstances.R).
