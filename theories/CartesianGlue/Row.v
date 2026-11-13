(** C2's row: the names of C2's syntax that the functors of
    `LibCubical` are written over, each bound to C2's own, so that
    a file of C2 that holds unchanged at every rung includes the shared
    functor at this row.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full.

    System: CartesianGlue. Layer: syntax.

    License: MIT. *)

From Loquat.CartesianGlue Require Syntax.
From Loquat.LibCubical Require Equivalences.

Module R <: Loquat.LibCubical.Equivalences.EquivSyntax.
  Definition ty := Loquat.CartesianGlue.Syntax.ty.
  Definition tm := Loquat.CartesianGlue.Syntax.tm.
  Definition TSigma := Loquat.CartesianGlue.Syntax.TSigma.
  Definition TPi := Loquat.CartesianGlue.Syntax.TPi.
  Definition TPath := Loquat.CartesianGlue.Syntax.TPath.
  Definition var := Loquat.CartesianGlue.Syntax.var.
  Definition app := Loquat.CartesianGlue.Syntax.app.
  Definition fst := Loquat.CartesianGlue.Syntax.fst.
  Definition ty_ren := Loquat.CartesianGlue.Syntax.ty_ren.
  Definition tm_ren := Loquat.CartesianGlue.Syntax.tm_ren.
  Definition ty_dshift := Loquat.CartesianGlue.Syntax.ty_dshift.
End R.
