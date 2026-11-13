(** C1c's row of the instances of types and terms: the row of
    `RowContexts.v`, with the composition of C1a's substitutions of
    dimension terms, C1c's extension of a substitution by one term, its
    computations, and the laws of C1c's substitutions that
    `LibCubical/SubstInstancesRow.v`'s [SubstInstancesSyntax] takes,
    each bound to C1c's own.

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
  Definition scons := Loquat.CartesianPiSigma.Syntax.scons.
  Definition scons_0 u sigma := eq_refl (scons u sigma 0).
  Definition scons_S u sigma n := eq_refl (scons u sigma (S n)).
  Definition ty_ren_subst := Loquat.CartesianPiSigma.SubstLaws.ty_ren_subst.
  Definition tm_ren_subst := Loquat.CartesianPiSigma.SubstLaws.tm_ren_subst.
  Definition ty_dsubst_subst := Loquat.CartesianPiSigma.SubstLaws.ty_dsubst_subst.
  Definition tm_dsubst_subst := Loquat.CartesianPiSigma.SubstLaws.tm_dsubst_subst.
  Definition ty_subst_comp := Loquat.CartesianPiSigma.SubstLaws.ty_subst_comp.
  Definition tm_subst_comp := Loquat.CartesianPiSigma.SubstLaws.tm_subst_comp.
End R.
