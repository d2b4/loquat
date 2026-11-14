(** Typing of the parts of C4's Kan equation of Glue types that do not
    compose in a Glue type: a contraction joins its centre to any
    element; [contr_extend] extends a partial element of a contractible
    type; where [α] holds, [glue_to_fiber] puts an element of a Glue
    type in the fiber of its equivalence over its [unglue]; and the
    second component of an equivalence contracts each fiber.

    Source: Written here, following C3's FiberTyping.v
    (CartesianCircle), whose statements and proofs hold unchanged over
    C4's judgments, and through it C2's FiberTyping.v (CartesianGlue),
    itself written for the definitions of Angiuli, Brunerie, Coquand,
    Harper, Hou (Favonia) and Licata, Syntax and models of Cartesian
    cubical type theory, Mathematical Structures in Computer Science 31,
    2021, published version, §2.7 ([Contractible], [HFiber], [Equiv] and
    [contr_extend_partial], pp. 442–443) and §2.11 ([glue_to_fiber], p.
    448), which give the types of [contr_extend_partial] (p. 442) and
    [glue_to_fiber] (p. 448), the latter with the reasons its two
    components are typed, but derive neither.

    The proofs are LibCubical's, taken at this rung's row
    ([RowFiberTyping.v]) by the functor of LibCubical's
    [FiberTypingRow.v], which proves the laws of this rung's syntax
    that they use.

    System: CartesianUniverses. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianUniverses Require Export FillTyping EquivTyping.
From Loquat.CartesianUniverses Require RowFiberTyping.
From Loquat.LibCubical Require FiberTypingRow.

Include Loquat.LibCubical.FiberTypingRow.Make (Loquat.CartesianUniverses.RowFiberTyping.R).
