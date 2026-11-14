(** Typing of C4's weak glue: [wglue (α ↦ h) (b) (β ↦ g)] is in the
    Glue type when [h] is in the fiber over [b] where [α] holds, [g] is
    in the Glue type with [unglue g] equal to [b] where [β] holds, and
    [h] is [g]'s fiber where both hold.

    Source: Written here, following C3's WeakGlueTyping.v
    (CartesianCircle), whose statements and proofs hold unchanged over
    C4's judgments, and through it C2's WeakGlueTyping.v
    (CartesianGlue), itself written for the weak glue of Angiuli,
    Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax and
    models of Cartesian cubical type theory, Mathematical Structures in
    Computer Science 31, 2021, published version, §2.11 (p. 448), which
    says that it is in the Glue type (where [α] holds, the composition
    in [B] is [f(fst h)] at its end) without a derivation. The proofs
    are LibCubical's, taken at this rung's row ([RowWeakGlueTyping.v])
    by the functor of LibCubical's [WeakGlueTypingRow.v], which proves
    the two laws of this rung's syntax that they use.

    System: CartesianUniverses. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianUniverses Require Export FiberTyping.
From Loquat.CartesianUniverses Require RowWeakGlueTyping.
From Loquat.LibCubical Require WeakGlueTypingRow.

Include Loquat.LibCubical.WeakGlueTypingRow.Make (Loquat.CartesianUniverses.RowWeakGlueTyping.R).

(** Close an inclusion of cofibration contexts. *)
Ltac inc := intros ? ?; simpl in *; tauto.
