(** C3's row: the names of C3's syntax that the functors of
    `LibCubical` are written over, each bound to C3's own, so that
    a file of C3 that holds unchanged at every rung includes the shared
    functor at this row.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full.

    System: CartesianCircle. Layer: syntax.

    License: MIT. *)

From Loquat.CartesianCircle Require Syntax.
From Loquat.LibCubical Require Equivalences ComGlue.

Module R <: Loquat.LibCubical.ComGlue.GlueSyntax.
  Definition ty := Loquat.CartesianCircle.Syntax.ty.
  Definition tm := Loquat.CartesianCircle.Syntax.tm.
  Definition TSigma := Loquat.CartesianCircle.Syntax.TSigma.
  Definition TPi := Loquat.CartesianCircle.Syntax.TPi.
  Definition TPath := Loquat.CartesianCircle.Syntax.TPath.
  Definition var := Loquat.CartesianCircle.Syntax.var.
  Definition app := Loquat.CartesianCircle.Syntax.app.
  Definition fst := Loquat.CartesianCircle.Syntax.fst.
  Definition ty_ren := Loquat.CartesianCircle.Syntax.ty_ren.
  Definition tm_ren := Loquat.CartesianCircle.Syntax.tm_ren.
  Definition ty_dshift := Loquat.CartesianCircle.Syntax.ty_dshift.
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
  Definition pair := Loquat.CartesianCircle.Syntax.pair.
  Definition snd := Loquat.CartesianCircle.Syntax.snd.
  Definition plam := Loquat.CartesianCircle.Syntax.plam.
  Definition papp := Loquat.CartesianCircle.Syntax.papp.
  Definition com := Loquat.CartesianCircle.Syntax.com.
  Definition tsplit := Loquat.CartesianCircle.Syntax.tsplit.
  Definition glue := Loquat.CartesianCircle.Syntax.glue.
  Definition unglue := Loquat.CartesianCircle.Syntax.unglue.
  Definition tm_dshift := Loquat.CartesianCircle.Syntax.tm_dshift.
  Definition ty_dsubst1 := Loquat.CartesianCircle.Syntax.ty_dsubst1.
  Definition tm_dsubst1 := Loquat.CartesianCircle.Syntax.tm_dsubst1.
  Definition ty_subst1 := Loquat.CartesianCircle.Syntax.ty_subst1.
  Definition hcom := Loquat.CartesianCircle.Syntax.hcom.
  Definition fill := Loquat.CartesianCircle.Syntax.fill.
End R.
