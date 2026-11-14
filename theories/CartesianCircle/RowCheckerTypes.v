(** C3's row of the type checker's cases for the formation of
    types: the row of `RowPrimes.v`, with C3's types of decisions,
    which `LibCubical/CheckerTypesRow.v`'s [CheckerTypesJudgments] takes
    with the row's types, judgments, rules and inversions, each bound to
    C3's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full.

    System: CartesianCircle. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianCircle Require CheckerCases RowPrimes.
From Loquat.LibCubical Require CheckerTypesRow.

Module R <: Loquat.LibCubical.CheckerTypesRow.CheckerTypesJudgments.
  Include Loquat.CartesianCircle.RowPrimes.R.
  Definition formed := Loquat.CartesianCircle.CheckerCases.formed.
  Definition checked := Loquat.CartesianCircle.CheckerCases.checked.
  Definition forms := Loquat.CartesianCircle.CheckerCases.forms.
  Definition checks := Loquat.CartesianCircle.CheckerCases.checks.
End R.
