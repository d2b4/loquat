(** C5's row: the names of C5's syntax that the functors of
    `LibCubical` are written over, each bound to C5's own, so that
    a file of C5 that holds unchanged at every rung includes the shared
    functor at this row.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full.

    System: CartesianTarget. Layer: syntax.

    License: MIT. *)

From Loquat.CartesianTarget Require Syntax.
From Loquat.LibCubical Require Equivalences.

Module R <: Loquat.LibCubical.Equivalences.EquivSyntax.
  Definition ty := Loquat.CartesianTarget.Syntax.ty.
  Definition tm := Loquat.CartesianTarget.Syntax.tm.
  Definition TSigma := Loquat.CartesianTarget.Syntax.TSigma.
  Definition TPi := Loquat.CartesianTarget.Syntax.TPi.
  Definition TPath := Loquat.CartesianTarget.Syntax.TPath.
  Definition var := Loquat.CartesianTarget.Syntax.var.
  Definition app := Loquat.CartesianTarget.Syntax.app.
  Definition fst := Loquat.CartesianTarget.Syntax.fst.
  Definition ty_ren := Loquat.CartesianTarget.Syntax.ty_ren.
  Definition tm_ren := Loquat.CartesianTarget.Syntax.tm_ren.
  Definition ty_dshift := Loquat.CartesianTarget.Syntax.ty_dshift.
End R.
