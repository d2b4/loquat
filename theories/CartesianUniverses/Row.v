(** C4's row: the names of C4's syntax that the functors of
    `LibCubical` are written over, each bound to C4's own, so that
    a file of C4 that holds unchanged at every rung includes the shared
    functor at this row.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full.

    System: CartesianUniverses. Layer: syntax.

    License: MIT. *)

From Loquat.CartesianUniverses Require Syntax.
From Loquat.LibCubical Require Equivalences.

Module R <: Loquat.LibCubical.Equivalences.EquivSyntax.
  Definition ty := Loquat.CartesianUniverses.Syntax.ty.
  Definition tm := Loquat.CartesianUniverses.Syntax.tm.
  Definition TSigma := Loquat.CartesianUniverses.Syntax.TSigma.
  Definition TPi := Loquat.CartesianUniverses.Syntax.TPi.
  Definition TPath := Loquat.CartesianUniverses.Syntax.TPath.
  Definition var := Loquat.CartesianUniverses.Syntax.var.
  Definition app := Loquat.CartesianUniverses.Syntax.app.
  Definition fst := Loquat.CartesianUniverses.Syntax.fst.
  Definition ty_ren := Loquat.CartesianUniverses.Syntax.ty_ren.
  Definition tm_ren := Loquat.CartesianUniverses.Syntax.tm_ren.
  Definition ty_dshift := Loquat.CartesianUniverses.Syntax.ty_dshift.
End R.
