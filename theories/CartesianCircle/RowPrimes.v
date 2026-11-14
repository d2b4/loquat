(** C3's row of equality of types glued from prime faces: the row of
    `RowSysFaces.v`, with C1a's prime lists, its gluing over them and
    its least hypotheses, which `LibCubical/PrimesRow.v`'s
    [PrimesJudgments] takes with the row's judgments, rules and laws,
    each bound to C3's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full.

    System: CartesianCircle. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianInterval Require Decision Pointed.
From Loquat.CartesianCircle Require RowSysFaces.
From Loquat.LibCubical Require PrimesRow.

Module R <: Loquat.LibCubical.PrimesRow.PrimesJudgments.
  Include Loquat.CartesianCircle.RowSysFaces.R.
  Definition cof_prime := Loquat.CartesianInterval.Decision.cof_prime.
  Definition cover_primes := Loquat.CartesianInterval.Pointed.cover_primes.
  Definition cof_le_bot := Loquat.CartesianInterval.Pointed.cof_le_bot.
End R.
