(** C5's row of contexts: the row of `Row.v`, with the operations of
    C1a's dimension terms and of C5's syntax, C5's membership of
    contexts, and the computations and laws that
    `LibCubical/ContextLaws.v`'s [Make] takes, the fields of its
    [ContextSyntax], each bound to C5's own; and the fields that two of
    the rows above it both take (`RowLaws.v`, `RowKanTyping.v`,
    `RowEquivTyping.v`, `RowGlueTyping.v`, `RowIdentityEquivTyping.v`,
    `RowIsEquivTyping.v`): the substitution of cofibrations and the
    shift of their contexts, five computations and laws of the
    substitutions, the function former [lam], the decoding [TEl] of
    codes, and the single substitutions of a term with
    [ty_subst1_shift]. `RowLaws.v` extends it.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each computation holds by
    [eq_refl].

    System: CartesianTarget. Layer: syntax.

    License: MIT. *)

From Loquat.CartesianInterval Require SyntaxLaws.
From Loquat.CartesianInterval_Conj Require Syntax.
From Loquat.CartesianTarget Require Row Syntax SyntaxLaws SubstLaws.
From Loquat.LibCubical Require ContextLaws.

Module R <: Loquat.LibCubical.ContextLaws.ContextSyntax.
  Include Loquat.CartesianTarget.Row.R.
  Definition dsubst := Loquat.CartesianInterval.Syntax.dsubst.
  Definition dscons := Loquat.CartesianInterval.Syntax.dscons.
  Definition dshift := Loquat.CartesianInterval.Syntax.dshift.
  Definition dup := Loquat.CartesianInterval.Syntax.dup.
  Definition ty_subst := Loquat.CartesianTarget.Syntax.ty_subst.
  Definition tm_subst := Loquat.CartesianTarget.Syntax.tm_subst.
  Definition ty_dsubst := Loquat.CartesianTarget.Syntax.ty_dsubst.
  Definition tm_dsubst := Loquat.CartesianTarget.Syntax.tm_dsubst.
  Definition dlift := Loquat.CartesianTarget.Syntax.dlift.
  Definition in_ctx := Loquat.CartesianTarget.Syntax.in_ctx.
  Definition dshift_ctx := Loquat.CartesianTarget.Syntax.dshift_ctx.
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
  Definition in_here := Loquat.CartesianTarget.Syntax.in_here.
  Definition in_there := Loquat.CartesianTarget.Syntax.in_there.
  Definition in_ctx_ind := Loquat.CartesianTarget.Syntax.in_ctx_ind.
  Definition ty_dsubst_ext := Loquat.CartesianTarget.SyntaxLaws.ty_dsubst_ext.
  Definition tm_dsubst_ext := Loquat.CartesianTarget.SyntaxLaws.tm_dsubst_ext.
  Definition ty_dsubst_id := Loquat.CartesianTarget.SyntaxLaws.ty_dsubst_id.
  Definition ty_dsubst_comp := Loquat.CartesianTarget.SyntaxLaws.ty_dsubst_comp.
  Definition tm_dsubst_comp := Loquat.CartesianTarget.SyntaxLaws.tm_dsubst_comp.
  Definition ty_dsubst_ren := Loquat.CartesianTarget.SyntaxLaws.ty_dsubst_ren.
  Definition ty_ren_ext := Loquat.CartesianTarget.SyntaxLaws.ty_ren_ext.
  Definition ty_ren_comp := Loquat.CartesianTarget.SyntaxLaws.ty_ren_comp.
  Definition ty_subst_ren := Loquat.CartesianTarget.SubstLaws.ty_subst_ren.
  Definition tm_subst_ren := Loquat.CartesianTarget.SubstLaws.tm_subst_ren.
  Definition ty_subst_id := Loquat.CartesianTarget.SubstLaws.ty_subst_id.
  Definition tm_subst_id := Loquat.CartesianTarget.SubstLaws.tm_subst_id.
  Definition ty_ren_dshift := Loquat.CartesianTarget.SyntaxLaws.ty_ren_dshift.
  Definition ty_dsubst_up_shift := Loquat.CartesianTarget.SyntaxLaws.ty_dsubst_up_shift.
  Definition ty_dsubst1_shift := Loquat.CartesianTarget.SyntaxLaws.ty_dsubst1_shift.
  Definition ty_subst_dsubst1 := Loquat.CartesianTarget.SubstLaws.ty_subst_dsubst1.
  Definition tm_subst_dsubst1 := Loquat.CartesianTarget.SubstLaws.tm_subst_dsubst1.
  Definition csubst := Loquat.CartesianInterval_Conj.Syntax.csubst.
  Definition dsubst_d0 sigma := eq_refl (dsubst sigma d0).
  Definition dsubst_d1 sigma := eq_refl (dsubst sigma d1).
  Definition csubst_up_shift := Loquat.CartesianInterval_Conj.Syntax.csubst_up_shift.
  Definition ty_dsubst_dsubst1 := Loquat.CartesianTarget.SyntaxLaws.ty_dsubst_dsubst1.
  Definition tm_dsubst_dsubst1 := Loquat.CartesianTarget.SyntaxLaws.tm_dsubst_dsubst1.
  Definition TEl := Loquat.CartesianTarget.Syntax.TEl.
  Definition lam := Loquat.CartesianTarget.Syntax.lam.
  Definition cshift_ctx := Loquat.CartesianInterval_Conj.Syntax.cshift_ctx.
  Definition ty_subst1 := Loquat.CartesianTarget.Syntax.ty_subst1.
  Definition tm_subst1 := Loquat.CartesianTarget.Syntax.tm_subst1.
  Definition ty_subst1_shift := Loquat.CartesianTarget.SubstLaws.ty_subst1_shift.
End R.
