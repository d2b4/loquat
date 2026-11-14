(** The typing of the right side of C5's Kan equation of Glue types:
    when the left side has the premises of a [com], the incoherent
    composition [icom_glue] and the aligned composition [com_glue] have
    the type of the left side.

    Source: Written here, following C4's ComGlueTyping.v
    (CartesianUniverses), whose statements and proofs hold unchanged
    over C5's judgments, and through it C2's ComGlueTyping.v
    (CartesianGlue), itself written for the equation of Angiuli,
    Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax and
    models of Cartesian cubical type theory, Mathematical Structures in
    Computer Science 31, 2021, published version, §2.7 ([adjust_com], p.
    443) and §2.11 (pp. 448–449), which defines it from [adjust_com] and
    the incoherent composition [icom], argues in prose that the parts of
    [icom] are typed, and gives no derivation that the right side has
    the left side's type. The tube of the incoherent composition is the
    left side's tube at [r'] and its base where [r = r']; there the
    [unglue]s of the base at [r] and at [r'] are equal, by
    [TypingInversion.v]'s argument for a term under the line's
    cofibration. Where [∀z.α] holds, the line is [T] all along. The
    proofs are LibCubical's, taken at this rung's row
    ([RowComGlueTyping.v]) by the functor of LibCubical's
    [ComGlueTypingRow.v].

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require Export WeakGlueTyping TypingInversion.
From Loquat.CartesianTarget Require RowComGlueTyping.
From Loquat.LibCubical Require ComGlueTypingRow.

Include Loquat.LibCubical.ComGlueTypingRow.Make (Loquat.CartesianTarget.RowComGlueTyping.R).
