(** C2's row of the instances of types and terms: the row of
    `RowContexts.v`, with the composition of C1a's substitutions of
    dimension terms and the laws of C2's substitutions that
    `LibCubical/SubstInstancesRow.v`'s [SubstInstancesSyntax] takes,
    each bound to C2's own. C2's extension of a substitution by one
    term and its computations are `RowContexts.v`'s.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each computation holds by
    [eq_refl].

    System: CartesianGlue. Layer: syntax.

    License: MIT. *)

From Loquat.CartesianInterval Require Stages.
From Loquat.CartesianGlue Require RowContexts SubstLaws.
From Loquat.LibCubical Require SubstInstancesRow.

Module R <: Loquat.LibCubical.SubstInstancesRow.SubstInstancesSyntax.
  Include Loquat.CartesianGlue.RowContexts.R.
  Definition dcomp := Loquat.CartesianInterval.Stages.dcomp.
  Definition tm_ren_subst := Loquat.CartesianGlue.SubstLaws.tm_ren_subst.
  Definition ty_subst_comp := Loquat.CartesianGlue.SubstLaws.ty_subst_comp.
  Definition tm_subst_comp := Loquat.CartesianGlue.SubstLaws.tm_subst_comp.
End R.
