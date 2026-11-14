(** C1c's row of contexts: the operations of C1a's dimension terms and
    of C1c's syntax, C1c's membership of contexts, and the computations
    and laws that `LibCubical/ContextLaws.v`'s [Make] takes, the fields
    of its [ContextSyntax], each bound to C1c's own. With them, C1c's
    extension of a substitution by one term, its computations and two
    laws of its substitutions, which `RowSubstInstances.v` and
    `RowOpenSubst.v` both take, and two laws of its substitutions,
    which `RowSubstInstances.v` and `RowOpenInstances.v` both take.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each computation holds by
    [eq_refl].

    System: CartesianPiSigma. Layer: syntax.

    License: MIT. *)

From Loquat.CartesianInterval Require SyntaxLaws.
From Loquat.CartesianPiSigma Require SubstLaws Syntax SyntaxLaws.
From Loquat.LibCubical Require ContextLaws.

Module R <: Loquat.LibCubical.ContextLaws.ContextSyntax.
  Definition dim := Loquat.CartesianInterval.Syntax.dim.
  Definition dvar := Loquat.CartesianInterval.Syntax.dvar.
  Definition dsubst := Loquat.CartesianInterval.Syntax.dsubst.
  Definition dscons := Loquat.CartesianInterval.Syntax.dscons.
  Definition dshift := Loquat.CartesianInterval.Syntax.dshift.
  Definition dup := Loquat.CartesianInterval.Syntax.dup.
  Definition ty := Loquat.CartesianPiSigma.Syntax.ty.
  Definition tm := Loquat.CartesianPiSigma.Syntax.tm.
  Definition ty_ren := Loquat.CartesianPiSigma.Syntax.ty_ren.
  Definition tm_ren := Loquat.CartesianPiSigma.Syntax.tm_ren.
  Definition ty_subst := Loquat.CartesianPiSigma.Syntax.ty_subst.
  Definition tm_subst := Loquat.CartesianPiSigma.Syntax.tm_subst.
  Definition ty_dsubst := Loquat.CartesianPiSigma.Syntax.ty_dsubst.
  Definition tm_dsubst := Loquat.CartesianPiSigma.Syntax.tm_dsubst.
  Definition var := Loquat.CartesianPiSigma.Syntax.var.
  Definition dlift := Loquat.CartesianPiSigma.Syntax.dlift.
  Definition ty_dshift := Loquat.CartesianPiSigma.Syntax.ty_dshift.
  Definition ty_dsubst1 := Loquat.CartesianPiSigma.Syntax.ty_dsubst1.
  Definition tm_dsubst1 := Loquat.CartesianPiSigma.Syntax.tm_dsubst1.
  Definition in_ctx := Loquat.CartesianPiSigma.Syntax.in_ctx.
  Definition dshift_ctx := Loquat.CartesianPiSigma.Syntax.dshift_ctx.
  Definition dscons_0 r rho := eq_refl (dscons r rho 0).
  Definition dscons_S r rho n := eq_refl (dscons r rho (S n)).
  Definition dsubst_dvar sigma n := eq_refl (dsubst sigma (dvar n)).
  Definition dshift_def n := eq_refl (dshift n).
  Definition dsubst_id := Loquat.CartesianInterval.SyntaxLaws.dsubst_id.
  Definition dup_dscons := Loquat.CartesianInterval.SyntaxLaws.dup_dscons.
  Definition ty_dshift_def A := eq_refl (ty_dshift A).
  Definition ty_dsubst1_def r A := eq_refl (ty_dsubst1 r A).
  Definition tm_dsubst1_def r t := eq_refl (tm_dsubst1 r t).
  Definition dshift_ctx_def Gamma := eq_refl (dshift_ctx Gamma).
  Definition in_here := Loquat.CartesianPiSigma.Syntax.in_here.
  Definition in_there := Loquat.CartesianPiSigma.Syntax.in_there.
  Definition in_ctx_ind := Loquat.CartesianPiSigma.Syntax.in_ctx_ind.
  Definition ty_dsubst_ext := Loquat.CartesianPiSigma.SyntaxLaws.ty_dsubst_ext.
  Definition tm_dsubst_ext := Loquat.CartesianPiSigma.SyntaxLaws.tm_dsubst_ext.
  Definition ty_dsubst_id := Loquat.CartesianPiSigma.SyntaxLaws.ty_dsubst_id.
  Definition ty_dsubst_comp := Loquat.CartesianPiSigma.SyntaxLaws.ty_dsubst_comp.
  Definition tm_dsubst_comp := Loquat.CartesianPiSigma.SyntaxLaws.tm_dsubst_comp.
  Definition ty_dsubst_ren := Loquat.CartesianPiSigma.SyntaxLaws.ty_dsubst_ren.
  Definition ty_ren_ext := Loquat.CartesianPiSigma.SyntaxLaws.ty_ren_ext.
  Definition ty_ren_comp := Loquat.CartesianPiSigma.SyntaxLaws.ty_ren_comp.
  Definition ty_subst_ren := Loquat.CartesianPiSigma.SubstLaws.ty_subst_ren.
  Definition tm_subst_ren := Loquat.CartesianPiSigma.SubstLaws.tm_subst_ren.
  Definition ty_subst_id := Loquat.CartesianPiSigma.SubstLaws.ty_subst_id.
  Definition tm_subst_id := Loquat.CartesianPiSigma.SubstLaws.tm_subst_id.
  Definition ty_ren_dshift := Loquat.CartesianPiSigma.SyntaxLaws.ty_ren_dshift.
  Definition ty_dsubst_up_shift := Loquat.CartesianPiSigma.SyntaxLaws.ty_dsubst_up_shift.
  Definition ty_dsubst1_shift := Loquat.CartesianPiSigma.SyntaxLaws.ty_dsubst1_shift.
  Definition ty_subst_dsubst1 := Loquat.CartesianPiSigma.SubstLaws.ty_subst_dsubst1.
  Definition tm_subst_dsubst1 := Loquat.CartesianPiSigma.SubstLaws.tm_subst_dsubst1.
  Definition scons := Loquat.CartesianPiSigma.Syntax.scons.
  Definition scons_0 u sigma := eq_refl (scons u sigma 0).
  Definition scons_S u sigma n := eq_refl (scons u sigma (S n)).
  Definition ty_dsubst_subst := Loquat.CartesianPiSigma.SubstLaws.ty_dsubst_subst.
  Definition ty_ren_subst := Loquat.CartesianPiSigma.SubstLaws.ty_ren_subst.
  Definition tm_dsubst_subst := Loquat.CartesianPiSigma.SubstLaws.tm_dsubst_subst.
  Definition tm_ren_subst := Loquat.CartesianPiSigma.SubstLaws.tm_ren_subst.
  Definition ty_subst_comp := Loquat.CartesianPiSigma.SubstLaws.ty_subst_comp.
End R.
