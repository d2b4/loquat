(** Laws of C4's contexts that mention no judgment: contexts under a
    substitution of dimension terms, and renamings between contexts,
    with the laws of types and terms they use. The laws are
    LibCubical.Contexts's, taken at this rung's row of contexts
    ([RowContexts.v]) by the functor of LibCubical's [ContextLaws.v].

    Source: Written here, following Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.3 (dimension substitution, p. 436) and §2.6
    (the weakening and exchange of term variables, p. 441, whose
    renamings between contexts these laws serve; the paper states no law
    of contexts); C3's [ContextLaws.v] (CartesianCircle), C2's and
    C1c's, after C1b's [SyntaxDimLaws.v], the part on contexts, over
    C4's types.

    System: CartesianUniverses. Layer: syntax.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export SubstLaws.
From Loquat.CartesianUniverses Require RowContexts.
From Loquat.LibCubical Require ContextLaws.

(** A context after a substitution of dimensions. *)
Notation dctx sigma Gamma := (map (ty_dsubst sigma) Gamma).

Include Loquat.LibCubical.ContextLaws.Make (Loquat.CartesianUniverses.RowContexts.R).
