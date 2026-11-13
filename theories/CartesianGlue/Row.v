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
From Loquat.LibCubical Require Equivalences ComGlue.

Module R <: Loquat.LibCubical.ComGlue.GlueSyntax.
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
  Definition dim := Loquat.CartesianInterval.Syntax.dim.
  Definition cof := Loquat.CartesianInterval.Syntax.cof.
  Definition d0 := Loquat.CartesianInterval.Syntax.d0.
  Definition d1 := Loquat.CartesianInterval.Syntax.d1.
  Definition dvar := Loquat.CartesianInterval.Syntax.dvar.
  Definition ceq := Loquat.CartesianInterval.Syntax.ceq.
  Definition cor := Loquat.CartesianInterval.Syntax.cor.
  Definition call := Loquat.CartesianInterval.Syntax.call.
  Definition cshift := Loquat.CartesianInterval.Syntax.cshift.
  Definition csubst1 := Loquat.CartesianInterval.Syntax.csubst1.
  Definition pair := Loquat.CartesianGlue.Syntax.pair.
  Definition snd := Loquat.CartesianGlue.Syntax.snd.
  Definition plam := Loquat.CartesianGlue.Syntax.plam.
  Definition papp := Loquat.CartesianGlue.Syntax.papp.
  Definition com := Loquat.CartesianGlue.Syntax.com.
  Definition tsplit := Loquat.CartesianGlue.Syntax.tsplit.
  Definition glue := Loquat.CartesianGlue.Syntax.glue.
  Definition unglue := Loquat.CartesianGlue.Syntax.unglue.
  Definition tm_dshift := Loquat.CartesianGlue.Syntax.tm_dshift.
  Definition ty_dsubst1 := Loquat.CartesianGlue.Syntax.ty_dsubst1.
  Definition tm_dsubst1 := Loquat.CartesianGlue.Syntax.tm_dsubst1.
  Definition ty_subst1 := Loquat.CartesianGlue.Syntax.ty_subst1.
  Definition hcom := Loquat.CartesianGlue.Syntax.hcom.
  Definition fill := Loquat.CartesianGlue.Syntax.fill.
End R.
