(** C4's row of contexts: the row of `Row.v`, with the operations of
    C1a's dimension terms and of C4's syntax, C4's membership of
    contexts, and the computations and laws that
    `LibCubical/ContextLaws.v`'s [Make] takes, the fields of its
    [ContextSyntax], each bound to C4's own; and the fields that two of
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

    System: CartesianUniverses. Layer: syntax.

    License: MIT. *)

From Loquat.CartesianInterval Require Syntax SyntaxLaws.
From Loquat.CartesianUniverses Require Row Syntax SyntaxLaws SubstLaws.
From Loquat.LibCubical Require ContextLaws.

Module R <: Loquat.LibCubical.ContextLaws.ContextSyntax.
  Include Loquat.CartesianUniverses.Row.R.
  Definition dsubst := Loquat.CartesianInterval.Syntax.dsubst.
  Definition dscons := Loquat.CartesianInterval.Syntax.dscons.
  Definition dshift := Loquat.CartesianInterval.Syntax.dshift.
  Definition dup := Loquat.CartesianInterval.Syntax.dup.
  Definition ty_subst := Loquat.CartesianUniverses.Syntax.ty_subst.
  Definition tm_subst := Loquat.CartesianUniverses.Syntax.tm_subst.
  Definition ty_dsubst := Loquat.CartesianUniverses.Syntax.ty_dsubst.
  Definition tm_dsubst := Loquat.CartesianUniverses.Syntax.tm_dsubst.
  Definition dlift := Loquat.CartesianUniverses.Syntax.dlift.
  Definition in_ctx := Loquat.CartesianUniverses.Syntax.in_ctx.
  Definition dshift_ctx := Loquat.CartesianUniverses.Syntax.dshift_ctx.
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
  Definition in_here := Loquat.CartesianUniverses.Syntax.in_here.
  Definition in_there := Loquat.CartesianUniverses.Syntax.in_there.
  Definition in_ctx_ind := Loquat.CartesianUniverses.Syntax.in_ctx_ind.
  Definition ty_dsubst_ext := Loquat.CartesianUniverses.SyntaxLaws.ty_dsubst_ext.
  Definition tm_dsubst_ext := Loquat.CartesianUniverses.SyntaxLaws.tm_dsubst_ext.
  Definition ty_dsubst_id := Loquat.CartesianUniverses.SyntaxLaws.ty_dsubst_id.
  Definition ty_dsubst_comp := Loquat.CartesianUniverses.SyntaxLaws.ty_dsubst_comp.
  Definition tm_dsubst_comp := Loquat.CartesianUniverses.SyntaxLaws.tm_dsubst_comp.
  Definition ty_dsubst_ren := Loquat.CartesianUniverses.SyntaxLaws.ty_dsubst_ren.
  Definition ty_ren_ext := Loquat.CartesianUniverses.SyntaxLaws.ty_ren_ext.
  Definition ty_ren_comp := Loquat.CartesianUniverses.SyntaxLaws.ty_ren_comp.
  Definition ty_subst_ren := Loquat.CartesianUniverses.SubstLaws.ty_subst_ren.
  Definition tm_subst_ren := Loquat.CartesianUniverses.SubstLaws.tm_subst_ren.
  Definition ty_subst_id := Loquat.CartesianUniverses.SubstLaws.ty_subst_id.
  Definition tm_subst_id := Loquat.CartesianUniverses.SubstLaws.tm_subst_id.
  Definition ty_ren_dshift := Loquat.CartesianUniverses.SyntaxLaws.ty_ren_dshift.
  Definition ty_dsubst_up_shift := Loquat.CartesianUniverses.SyntaxLaws.ty_dsubst_up_shift.
  Definition ty_dsubst1_shift := Loquat.CartesianUniverses.SyntaxLaws.ty_dsubst1_shift.
  Definition ty_subst_dsubst1 := Loquat.CartesianUniverses.SubstLaws.ty_subst_dsubst1.
  Definition tm_subst_dsubst1 := Loquat.CartesianUniverses.SubstLaws.tm_subst_dsubst1.
  Definition csubst := Loquat.CartesianInterval.Syntax.csubst.
  Definition dsubst_d0 sigma := eq_refl (dsubst sigma d0).
  Definition dsubst_d1 sigma := eq_refl (dsubst sigma d1).
  Definition csubst_up_shift := Loquat.CartesianInterval.SyntaxLaws.csubst_up_shift.
  Definition ty_dsubst_dsubst1 := Loquat.CartesianUniverses.SyntaxLaws.ty_dsubst_dsubst1.
  Definition tm_dsubst_dsubst1 := Loquat.CartesianUniverses.SyntaxLaws.tm_dsubst_dsubst1.
  Definition TEl := Loquat.CartesianUniverses.Syntax.TEl.
  Definition lam := Loquat.CartesianUniverses.Syntax.lam.
  Definition cshift_ctx := Loquat.CartesianInterval.Syntax.cshift_ctx.
  Definition ty_subst1 := Loquat.CartesianUniverses.Syntax.ty_subst1.
  Definition tm_subst1 := Loquat.CartesianUniverses.Syntax.tm_subst1.
  Definition ty_subst1_shift := Loquat.CartesianUniverses.SubstLaws.ty_subst1_shift.
End R.
