(** C3's row of contexts: the row of `Row.v`, with the operations of C1a's
    dimension terms and of C3's syntax, C3's membership of contexts, and
    the computations and laws that `LibCubical/ContextLaws.v`'s [Make]
    takes, the fields of its [ContextSyntax], each bound to C3's own, and
    the fields that two of the rows above it both take (`RowLaws.v`,
    `RowKanTyping.v`, `RowEquivTyping.v`, `RowGlueTyping.v`,
    `RowOpenGlueRules.v`, `RowOpenKanPath.v`, `RowPathInversion.v`,
    `RowSubstInstances.v`, `RowOpenTermsGlue.v`, `RowOpenKanSigma.v`,
    `RowOpenKanPi.v`, `RowOpenSubst.v`, `RowOpenInstances.v`,
    `RowOpenTerms.v`, `RowOpenTermsPiSigma.v`): the
    substitution of cofibrations and the shift of their contexts, five
    computations and laws of the substitutions, Glue types, equivalences
    and their functions, three computations of the substitutions at [glue]
    and [unglue], two at [ceq] and [com], two of the substitution of terms
    at [glue] and [unglue], the two laws of a substitution of dimensions
    after one of terms, C1a's satisfaction of cofibrations by a stage, and
    the two computations of the substitution of dimensions at the
    projections, its computation at application, and the two laws by which
    renaming commutes with the substitution of dimensions, the lifting of a
    substitution of terms under a binder and its extension by one term,
    with their computations, and two laws of the substitution of terms
    after a shift and a renaming, the computations of the substitutions at
    a variable, and two laws of renaming, and the computations of the
    substitution of cofibrations at a disjunction and of terms at a
    variable, and eight computations of the substitutions at
    application, pairs, projections, abstractions and applications of
    a dimension, and [com]. `RowLaws.v` extends it.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each computation holds by [eq_refl].

    System: CartesianCircle. Layer: syntax.

    License: MIT. *)

From Loquat.CartesianInterval Require Instances Syntax SyntaxLaws.
From Loquat.CartesianCircle Require Equivalences Row SubstLaws Syntax SyntaxLaws.
From Loquat.LibCubical Require ContextLaws.

Module R <: Loquat.LibCubical.ContextLaws.ContextSyntax.
  Include Loquat.CartesianCircle.Row.R.
  Definition dsubst := Loquat.CartesianInterval.Syntax.dsubst.
  Definition dscons := Loquat.CartesianInterval.Syntax.dscons.
  Definition dshift := Loquat.CartesianInterval.Syntax.dshift.
  Definition dup := Loquat.CartesianInterval.Syntax.dup.
  Definition ty_subst := Loquat.CartesianCircle.Syntax.ty_subst.
  Definition tm_subst := Loquat.CartesianCircle.Syntax.tm_subst.
  Definition ty_dsubst := Loquat.CartesianCircle.Syntax.ty_dsubst.
  Definition tm_dsubst := Loquat.CartesianCircle.Syntax.tm_dsubst.
  Definition dlift := Loquat.CartesianCircle.Syntax.dlift.
  Definition in_ctx := Loquat.CartesianCircle.Syntax.in_ctx.
  Definition dshift_ctx := Loquat.CartesianCircle.Syntax.dshift_ctx.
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
  Definition in_here := Loquat.CartesianCircle.Syntax.in_here.
  Definition in_there := Loquat.CartesianCircle.Syntax.in_there.
  Definition in_ctx_ind := Loquat.CartesianCircle.Syntax.in_ctx_ind.
  Definition ty_dsubst_ext := Loquat.CartesianCircle.SyntaxLaws.ty_dsubst_ext.
  Definition tm_dsubst_ext := Loquat.CartesianCircle.SyntaxLaws.tm_dsubst_ext.
  Definition ty_dsubst_id := Loquat.CartesianCircle.SyntaxLaws.ty_dsubst_id.
  Definition ty_dsubst_comp := Loquat.CartesianCircle.SyntaxLaws.ty_dsubst_comp.
  Definition tm_dsubst_comp := Loquat.CartesianCircle.SyntaxLaws.tm_dsubst_comp.
  Definition ty_dsubst_ren := Loquat.CartesianCircle.SyntaxLaws.ty_dsubst_ren.
  Definition ty_ren_ext := Loquat.CartesianCircle.SyntaxLaws.ty_ren_ext.
  Definition ty_ren_comp := Loquat.CartesianCircle.SyntaxLaws.ty_ren_comp.
  Definition ty_subst_ren := Loquat.CartesianCircle.SubstLaws.ty_subst_ren.
  Definition tm_subst_ren := Loquat.CartesianCircle.SubstLaws.tm_subst_ren.
  Definition ty_subst_id := Loquat.CartesianCircle.SubstLaws.ty_subst_id.
  Definition tm_subst_id := Loquat.CartesianCircle.SubstLaws.tm_subst_id.
  Definition ty_ren_dshift := Loquat.CartesianCircle.SyntaxLaws.ty_ren_dshift.
  Definition ty_dsubst_up_shift := Loquat.CartesianCircle.SyntaxLaws.ty_dsubst_up_shift.
  Definition ty_dsubst1_shift := Loquat.CartesianCircle.SyntaxLaws.ty_dsubst1_shift.
  Definition ty_subst_dsubst1 := Loquat.CartesianCircle.SubstLaws.ty_subst_dsubst1.
  Definition tm_subst_dsubst1 := Loquat.CartesianCircle.SubstLaws.tm_subst_dsubst1.
  Definition csubst := Loquat.CartesianInterval.Syntax.csubst.
  Definition dsubst_d0 sigma := eq_refl (dsubst sigma d0).
  Definition dsubst_d1 sigma := eq_refl (dsubst sigma d1).
  Definition csubst_up_shift := Loquat.CartesianInterval.SyntaxLaws.csubst_up_shift.
  Definition ty_dsubst_dsubst1 := Loquat.CartesianCircle.SyntaxLaws.ty_dsubst_dsubst1.
  Definition tm_dsubst_dsubst1 := Loquat.CartesianCircle.SyntaxLaws.tm_dsubst_dsubst1.
  Definition cshift_ctx := Loquat.CartesianInterval.Syntax.cshift_ctx.
  Definition tm_dsubst_pair sigma t u := eq_refl (tm_dsubst sigma (pair t u)).
  Definition tm_dsubst_plam sigma t := eq_refl (tm_dsubst sigma (plam t)).
  Definition TGlue := Loquat.CartesianCircle.Syntax.TGlue.
  Definition equiv := Loquat.CartesianCircle.Equivalences.equiv.
  Definition equiv_fun := Loquat.CartesianCircle.Equivalences.equiv_fun.
  Definition tm_dsubst_glue sigma a t b := eq_refl (tm_dsubst sigma (glue a t b)).
  Definition tm_dsubst_unglue sigma a f g := eq_refl (tm_dsubst sigma (unglue a f g)).
  Definition tm_ren_glue xi a t b := eq_refl (tm_ren xi (glue a t b)).
  Definition csubst_ceq sigma r s := eq_refl (csubst sigma (ceq r s)).
  Definition tm_dsubst_com sigma A r r' a t b :=
    eq_refl (tm_dsubst sigma (com A r r' a t b)).
  Definition sat := Loquat.CartesianInterval.Instances.sat.
  Definition tm_subst_glue tau a t b := eq_refl (tm_subst tau (glue a t b)).
  Definition tm_subst_unglue tau a f g := eq_refl (tm_subst tau (unglue a f g)).
  Definition ty_dsubst_subst := Loquat.CartesianCircle.SubstLaws.ty_dsubst_subst.
  Definition tm_dsubst_subst := Loquat.CartesianCircle.SubstLaws.tm_dsubst_subst.
  Definition tm_dsubst_fst sigma t := eq_refl (tm_dsubst sigma (fst t)).
  Definition tm_dsubst_snd sigma t := eq_refl (tm_dsubst sigma (snd t)).
  Definition tm_dsubst_app sigma t u := eq_refl (tm_dsubst sigma (app t u)).
  Definition tm_dsubst_ren := Loquat.CartesianCircle.SyntaxLaws.tm_dsubst_ren.
  Definition ty_ren_dsubst1 := Loquat.CartesianCircle.SyntaxLaws.ty_ren_dsubst1.
  Definition up := Loquat.CartesianCircle.Syntax.up.
  Definition up_0 tau := eq_refl (up tau 0).
  Definition up_S tau n := eq_refl (up tau (S n)).
  Definition ty_subst_up_shift := Loquat.CartesianCircle.SubstLaws.ty_subst_up_shift.
  Definition scons := Loquat.CartesianCircle.Syntax.scons.
  Definition scons_0 u sigma := eq_refl (scons u sigma 0).
  Definition scons_S u sigma n := eq_refl (scons u sigma (S n)).
  Definition ty_ren_subst := Loquat.CartesianCircle.SubstLaws.ty_ren_subst.
  Definition tm_dsubst_var sigma n := eq_refl (tm_dsubst sigma (var n)).
  Definition tm_ren_var xi n := eq_refl (tm_ren xi (var n)).
  Definition tm_ren_comp := Loquat.CartesianCircle.SyntaxLaws.tm_ren_comp.
  Definition tm_ren_subst := Loquat.CartesianCircle.SubstLaws.tm_ren_subst.
  Definition csubst_cor sigma a b := eq_refl (csubst sigma (cor a b)).
  Definition tm_subst_var tau n := eq_refl (tm_subst tau (var n)).
  Definition tm_subst_app tau t u := eq_refl (tm_subst tau (app t u)).
  Definition tm_subst_pair tau t u := eq_refl (tm_subst tau (pair t u)).
  Definition tm_subst_fst tau t := eq_refl (tm_subst tau (fst t)).
  Definition tm_subst_snd tau t := eq_refl (tm_subst tau (snd t)).
  Definition tm_subst_plam tau t := eq_refl (tm_subst tau (plam t)).
  Definition tm_dsubst_papp sigma t r := eq_refl (tm_dsubst sigma (papp t r)).
  Definition tm_subst_papp tau t r := eq_refl (tm_subst tau (papp t r)).
  Definition tm_subst_com tau A r r' a t b := eq_refl (tm_subst tau (com A r r' a t b)).
  Definition ty_subst_comp := Loquat.CartesianCircle.SubstLaws.ty_subst_comp.
End R.
