(** C1c's row of the instances of types and terms: the row of
    `RowContexts.v`, with the composition of C1a's substitutions of
    dimension terms and the laws of C1c's substitutions that
    `LibCubical/SubstInstancesRow.v`'s [SubstInstancesSyntax] takes,
    each bound to C1c's own. C1c's extension of a substitution by one
    term, its computations and two laws of its substitutions are
    `RowContexts.v`'s.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each computation holds by
    [eq_refl].

    System: CartesianPiSigma. Layer: syntax.

    License: MIT. *)

From Loquat.CartesianInterval Require Stages.
From Loquat.CartesianPiSigma Require RowContexts SubstLaws.
From Loquat.LibCubical Require SubstInstancesRow.

Module R <: Loquat.LibCubical.SubstInstancesRow.SubstInstancesSyntax.
  Include Loquat.CartesianPiSigma.RowContexts.R.
  Definition dcomp := Loquat.CartesianInterval.Stages.dcomp.
  Definition tm_ren_subst := Loquat.CartesianPiSigma.SubstLaws.tm_ren_subst.
  Definition tm_dsubst_subst := Loquat.CartesianPiSigma.SubstLaws.tm_dsubst_subst.
  Definition ty_subst_comp := Loquat.CartesianPiSigma.SubstLaws.ty_subst_comp.
  Definition tm_subst_comp := Loquat.CartesianPiSigma.SubstLaws.tm_subst_comp.
End R.
