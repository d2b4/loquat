(** Computability of the introduction and elimination of C2's Glue
    types, for open terms: [unglue] of a computable element of a
    computable Glue type is computable, through the function of the
    type's equivalence where the cofibration holds; and [glue] of
    computable parts is computable, its [unglue] reducing to the part
    in the base.

    Source: Written here, for Huber, Canonicity for Cubical Type Theory,
    arXiv 1607.04156v2, Lemma 4.16 (3) and (5) (pp. 21–22), of which it
    proves computability only: (3)'s first conclusion at the type's own
    equivalence, without its boundary [φ ↦ w.1 u] or its second
    conclusion, and (5)(a) at one [glue] term, without (5)(b) and
    (5)(c), which the row's judgmental rules state. It is stated for
    C2's computability of open terms (OpenComputability.v), and proved
    stage by stage with Reflection.v's [reflect]. The theorems are
    LibCubical's, taken at this rung's row of the computability of
    [glue] and [unglue] ([RowOpenGlueRules.v]) by the functor of
    LibCubical's [OpenGlueRulesRow.v].

    System: CartesianGlue. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianGlue Require Export Reflection.
From Loquat.CartesianGlue Require RowOpenGlueRules.
From Loquat.LibCubical Require OpenGlueRulesRow.

Include Loquat.LibCubical.OpenGlueRulesRow.Make (Loquat.CartesianGlue.RowOpenGlueRules.R).
