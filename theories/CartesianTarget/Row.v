(** C5's row: the names of C5's syntax that the functors of
    `LibCubical` are written over, each bound to C5's own, so that
    a file of C5 that holds unchanged at every rung includes the shared
    functor at this row.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full.

    System: CartesianTarget. Layer: syntax.

    License: MIT. *)

From Loquat.CartesianInterval_Conj Require Syntax.
From Loquat.CartesianTarget Require Syntax.
From Loquat.LibCubical Require Equivalences ComGlue.

Module R <: Loquat.LibCubical.ComGlue.GlueSyntax.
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
  Definition dim := Loquat.CartesianInterval.Syntax.dim.
  Definition cof := Loquat.CartesianInterval_Conj.Syntax.cof.
  Definition d0 := Loquat.CartesianInterval.Syntax.d0.
  Definition d1 := Loquat.CartesianInterval.Syntax.d1.
  Definition dvar := Loquat.CartesianInterval.Syntax.dvar.
  Definition dshift_dim := Loquat.CartesianInterval.Syntax.dshift_dim.
  Definition ceq := Loquat.CartesianInterval_Conj.Syntax.ceq.
  Definition cor := Loquat.CartesianInterval_Conj.Syntax.cor.
  Definition call := Loquat.CartesianInterval_Conj.Syntax.call.
  Definition cshift := Loquat.CartesianInterval_Conj.Syntax.cshift.
  Definition csubst1 := Loquat.CartesianInterval_Conj.Syntax.csubst1.
  Definition pair := Loquat.CartesianTarget.Syntax.pair.
  Definition snd := Loquat.CartesianTarget.Syntax.snd.
  Definition plam := Loquat.CartesianTarget.Syntax.plam.
  Definition papp := Loquat.CartesianTarget.Syntax.papp.
  Definition com := Loquat.CartesianTarget.Syntax.com.
  Definition tsplit := Loquat.CartesianTarget.Syntax.tsplit.
  Definition glue := Loquat.CartesianTarget.Syntax.glue.
  Definition unglue := Loquat.CartesianTarget.Syntax.unglue.
  Definition tm_dshift := Loquat.CartesianTarget.Syntax.tm_dshift.
  Definition ty_dsubst1 := Loquat.CartesianTarget.Syntax.ty_dsubst1.
  Definition tm_dsubst1 := Loquat.CartesianTarget.Syntax.tm_dsubst1.
  Definition hcom := Loquat.CartesianTarget.Syntax.hcom.
  Definition fill := Loquat.CartesianTarget.Syntax.fill.
  Definition coe := Loquat.CartesianTarget.Syntax.coe.
End R.
