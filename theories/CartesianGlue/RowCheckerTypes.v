(** C2's row of the type checker's cases for the formation of
    types: the row of `RowPrimes.v`, with C2's types of decisions,
    which `LibCubical/CheckerTypesRow.v`'s [CheckerTypesJudgments] takes
    with the row's types, judgments, rules and inversions, each bound to
    C2's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full.

    System: CartesianGlue. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianGlue Require CheckerCases RowPrimes.
From Loquat.LibCubical Require CheckerTypesRow.

Module R <: Loquat.LibCubical.CheckerTypesRow.CheckerTypesJudgments.
  Include Loquat.CartesianGlue.RowPrimes.R.
  Definition formed := Loquat.CartesianGlue.CheckerCases.formed.
  Definition checked := Loquat.CartesianGlue.CheckerCases.checked.
  Definition forms := Loquat.CartesianGlue.CheckerCases.forms.
  Definition checks := Loquat.CartesianGlue.CheckerCases.checks.
End R.
