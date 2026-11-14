(** Computability of weak glue and of the incoherent composition of
    C3's Glue types: [wglue (α ↦ h) (b) (β ↦ g)] is computable when [h]
    is computable in the fiber where [α] holds, [b] is computable, and
    [g] is computable in the Glue type where [β] holds; and the
    incoherent composition [icom_glue] of a computable tube and base is
    computable, given [com] at the types smaller than the Glue type.

    Source: Written here, following C2's OpenWeakGlue.v (CartesianGlue),
    for the definitions of Angiuli, Brunerie, Coquand, Harper, Hou
    (Favonia) and Licata, Syntax and models of Cartesian cubical type
    theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.11 ([wglue] and [icom], pp. 448–449), with the
    computability predicates of Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, §3 (pp. 6–8). The proofs are
    LibCubical's, taken at this rung's row ([RowOpenWeakGlue.v]) by the
    functor of LibCubical's [OpenWeakGlueRow.v].

    System: CartesianCircle. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianCircle Require Export OpenFiber ComGlueTyping.
From Loquat.CartesianCircle Require RowOpenWeakGlue.
From Loquat.LibCubical Require OpenWeakGlueRow.

Include Loquat.LibCubical.OpenWeakGlueRow.Make (Loquat.CartesianCircle.RowOpenWeakGlue.R).
