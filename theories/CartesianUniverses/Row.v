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
From Loquat.LibCubical Require Equivalences ComGlue.

Module R <: Loquat.LibCubical.ComGlue.GlueSyntax.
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
  Definition dim := Loquat.CartesianInterval.Syntax.dim.
  Definition cof := Loquat.CartesianInterval.Syntax.cof.
  Definition d0 := Loquat.CartesianInterval.Syntax.d0.
  Definition d1 := Loquat.CartesianInterval.Syntax.d1.
  Definition dvar := Loquat.CartesianInterval.Syntax.dvar.
  Definition dshift_dim := Loquat.CartesianInterval.Syntax.dshift_dim.
  Definition ceq := Loquat.CartesianInterval.Syntax.ceq.
  Definition cor := Loquat.CartesianInterval.Syntax.cor.
  Definition call := Loquat.CartesianInterval.Syntax.call.
  Definition cshift := Loquat.CartesianInterval.Syntax.cshift.
  Definition csubst1 := Loquat.CartesianInterval.Syntax.csubst1.
  Definition pair := Loquat.CartesianUniverses.Syntax.pair.
  Definition snd := Loquat.CartesianUniverses.Syntax.snd.
  Definition plam := Loquat.CartesianUniverses.Syntax.plam.
  Definition papp := Loquat.CartesianUniverses.Syntax.papp.
  Definition com := Loquat.CartesianUniverses.Syntax.com.
  Definition tsplit := Loquat.CartesianUniverses.Syntax.tsplit.
  Definition glue := Loquat.CartesianUniverses.Syntax.glue.
  Definition unglue := Loquat.CartesianUniverses.Syntax.unglue.
  Definition tm_dshift := Loquat.CartesianUniverses.Syntax.tm_dshift.
  Definition ty_dsubst1 := Loquat.CartesianUniverses.Syntax.ty_dsubst1.
  Definition tm_dsubst1 := Loquat.CartesianUniverses.Syntax.tm_dsubst1.
  Definition hcom := Loquat.CartesianUniverses.Syntax.hcom.
  Definition fill := Loquat.CartesianUniverses.Syntax.fill.
  Definition coe := Loquat.CartesianUniverses.Syntax.coe.
End R.
