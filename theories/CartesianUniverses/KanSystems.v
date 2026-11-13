(** Typing of systems in C4 that join a path to its endpoints: a
    system whose part on [α] applies a path to a dimension term [e], and
    whose parts on [e = 0] and [e = 1] are the endpoints of that path,
    is typed, is that endpoint where [e] is one, and equals any path
    that agrees with the first part on [α], applied to [e].

    Source: Written here, following C3's KanSystems.v (CartesianCircle),
    and through it C2's (CartesianGlue) and C1c's (CartesianPiSigma),
    whose statements and proofs hold unchanged over C4's judgments, for
    the tube of the Kan equation of path types of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.10 (p. 447), whose system
    [[α ↦ z.t x, (x = 0) ↦ _.a0, (x = 1) ↦ _.a1]] is binary here: [α]
    against a system of the two endpoints, whose faces bind [z], as [a0]
    and [a1] may depend on it.
    The proofs are LibCubical.KanSystems's, taken at this rung's
    row of typing ([RowTyping.v]) by the functor of LibCubical's
    [KanSystemsRow.v].

    System: CartesianUniverses. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianUniverses Require Export Inversion CofStability.
From Loquat.CartesianUniverses Require RowTyping.
From Loquat.LibCubical Require KanSystemsRow.

(** Close an entailment by a hypothesis. *)
Ltac hyp := apply E_hyp; simpl; tauto.

Include Loquat.LibCubical.KanSystemsRow.Make (Loquat.CartesianUniverses.RowTyping.R).
