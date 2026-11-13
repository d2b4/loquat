(** C4's row of laws: the row of `Row.v`, with the substitutions of
    C4's syntax, their computation rules at the formers that the
    definitions of `LibCubical/ComGlue.v`, `LibCubical/IdentityEquiv.v`
    and `LibCubical/ComU.v` use, and the laws that their proofs rewrite
    with, the fields of `LibCubical/ComU.v`'s [UniverseSyntax], each
    bound to C4's own.

    Source: Written here, as the reuse pilot's rows of laws
    (`docs/experiments/cubical-reuse.md`, "`ComGlueLaws.v` whole, with
    `ComGlue.v`"); each alias names its target in full, and each
    computation rule holds by [eq_refl].

    System: CartesianUniverses. Layer: syntax.

    License: MIT. *)

From Loquat.CartesianInterval Require SyntaxLaws.
From Loquat.CartesianUniverses Require Row ComLaws ContextLaws SubstLaws SyntaxLaws.
From Loquat.LibCubical Require ComU.

Module R <: Loquat.LibCubical.ComU.UniverseSyntax.
  Include Loquat.CartesianUniverses.Row.R.
  Definition dsubst := Loquat.CartesianInterval.Syntax.dsubst.
  Definition dup := Loquat.CartesianInterval.Syntax.dup.
  Definition csubst := Loquat.CartesianInterval.Syntax.csubst.
  Definition ty_dsubst := Loquat.CartesianUniverses.Syntax.ty_dsubst.
  Definition tm_dsubst := Loquat.CartesianUniverses.Syntax.tm_dsubst.
  Definition up := Loquat.CartesianUniverses.Syntax.up.
  Definition dlift := Loquat.CartesianUniverses.Syntax.dlift.
  Definition ty_subst := Loquat.CartesianUniverses.Syntax.ty_subst.
  Definition tm_subst := Loquat.CartesianUniverses.Syntax.tm_subst.
  Definition hcom_def A r r' a t b := eq_refl (hcom A r r' a t b).
  Definition dsubst_d0 sigma := eq_refl (dsubst sigma d0).
  Definition dsubst_d1 sigma := eq_refl (dsubst sigma d1).
  Definition dsubst_dvar sigma n := eq_refl (dsubst sigma (dvar n)).
  Definition dup_0 sigma := eq_refl (dup sigma 0).
  Definition csubst_ceq sigma r s := eq_refl (csubst sigma (ceq r s)).
  Definition csubst_cor sigma a b := eq_refl (csubst sigma (cor a b)).
  Definition csubst_call sigma a := eq_refl (csubst sigma (call a)).
  Definition up_0 tau := eq_refl (up tau 0).
  Definition up_S tau n := eq_refl (up tau (S n)).
  Definition ty_dsubst_TSigma sigma A B := eq_refl (ty_dsubst sigma (TSigma A B)).
  Definition ty_dsubst_TPi sigma A B := eq_refl (ty_dsubst sigma (TPi A B)).
  Definition ty_dsubst_TPath sigma A a0 a1 := eq_refl (ty_dsubst sigma (TPath A a0 a1)).
  Definition tm_dsubst_var sigma n := eq_refl (tm_dsubst sigma (var n)).
  Definition tm_dsubst_app sigma t u := eq_refl (tm_dsubst sigma (app t u)).
  Definition tm_dsubst_pair sigma t u := eq_refl (tm_dsubst sigma (pair t u)).
  Definition tm_dsubst_fst sigma t := eq_refl (tm_dsubst sigma (fst t)).
  Definition tm_dsubst_snd sigma t := eq_refl (tm_dsubst sigma (snd t)).
  Definition tm_dsubst_plam sigma t := eq_refl (tm_dsubst sigma (plam t)).
  Definition tm_dsubst_papp sigma t r := eq_refl (tm_dsubst sigma (papp t r)).
  Definition tm_dsubst_com sigma A r r' a t b := eq_refl (tm_dsubst sigma (com A r r' a t b)).
  Definition tm_dsubst_tsplit sigma a t b u := eq_refl (tm_dsubst sigma (tsplit a t b u)).
  Definition tm_dsubst_glue sigma a t b := eq_refl (tm_dsubst sigma (glue a t b)).
  Definition tm_dsubst_unglue sigma a f g := eq_refl (tm_dsubst sigma (unglue a f g)).
  Definition ty_ren_TSigma xi A B := eq_refl (ty_ren xi (TSigma A B)).
  Definition ty_ren_TPi xi A B := eq_refl (ty_ren xi (TPi A B)).
  Definition ty_ren_TPath xi A a0 a1 := eq_refl (ty_ren xi (TPath A a0 a1)).
  Definition tm_ren_var xi n := eq_refl (tm_ren xi (var n)).
  Definition tm_ren_app xi t u := eq_refl (tm_ren xi (app t u)).
  Definition tm_ren_pair xi t u := eq_refl (tm_ren xi (pair t u)).
  Definition tm_ren_fst xi t := eq_refl (tm_ren xi (fst t)).
  Definition tm_ren_snd xi t := eq_refl (tm_ren xi (snd t)).
  Definition tm_ren_plam xi t := eq_refl (tm_ren xi (plam t)).
  Definition tm_ren_papp xi t r := eq_refl (tm_ren xi (papp t r)).
  Definition tm_ren_com xi A r r' a t b := eq_refl (tm_ren xi (com A r r' a t b)).
  Definition tm_ren_tsplit xi a t b u := eq_refl (tm_ren xi (tsplit a t b u)).
  Definition tm_ren_glue xi a t b := eq_refl (tm_ren xi (glue a t b)).
  Definition tm_ren_unglue xi a f g := eq_refl (tm_ren xi (unglue a f g)).
  Definition ty_subst_TSigma tau A B := eq_refl (ty_subst tau (TSigma A B)).
  Definition ty_subst_TPi tau A B := eq_refl (ty_subst tau (TPi A B)).
  Definition ty_subst_TPath tau A a0 a1 := eq_refl (ty_subst tau (TPath A a0 a1)).
  Definition tm_subst_var tau n := eq_refl (tm_subst tau (var n)).
  Definition tm_subst_app tau t u := eq_refl (tm_subst tau (app t u)).
  Definition tm_subst_pair tau t u := eq_refl (tm_subst tau (pair t u)).
  Definition tm_subst_fst tau t := eq_refl (tm_subst tau (fst t)).
  Definition tm_subst_snd tau t := eq_refl (tm_subst tau (snd t)).
  Definition tm_subst_plam tau t := eq_refl (tm_subst tau (plam t)).
  Definition tm_subst_papp tau t r := eq_refl (tm_subst tau (papp t r)).
  Definition tm_subst_com tau A r r' a t b := eq_refl (tm_subst tau (com A r r' a t b)).
  Definition tm_subst_tsplit tau a t b u := eq_refl (tm_subst tau (tsplit a t b u)).
  Definition tm_subst_glue tau a t b := eq_refl (tm_subst tau (glue a t b)).
  Definition tm_subst_unglue tau a f g := eq_refl (tm_subst tau (unglue a f g)).
  Definition tm_ren_comp := Loquat.CartesianUniverses.SyntaxLaws.tm_ren_comp.
  Definition ty_ren_dshift := Loquat.CartesianUniverses.SyntaxLaws.ty_ren_dshift.
  Definition tm_ren_dshift := Loquat.CartesianUniverses.SyntaxLaws.tm_ren_dshift.
  Definition ty_ren_up_shift := Loquat.CartesianUniverses.ContextLaws.ty_ren_up_shift.
  Definition ty_dsubst_ren := Loquat.CartesianUniverses.SyntaxLaws.ty_dsubst_ren.
  Definition tm_dsubst_ren := Loquat.CartesianUniverses.SyntaxLaws.tm_dsubst_ren.
  Definition ty_dsubst_up_shift := Loquat.CartesianUniverses.SyntaxLaws.ty_dsubst_up_shift.
  Definition tm_dsubst_up_shift := Loquat.CartesianUniverses.SyntaxLaws.tm_dsubst_up_shift.
  Definition csubst_up_shift := Loquat.CartesianInterval.SyntaxLaws.csubst_up_shift.
  Definition ty_subst_dshift := Loquat.CartesianUniverses.SubstLaws.ty_subst_dshift.
  Definition tm_subst_dshift := Loquat.CartesianUniverses.SubstLaws.tm_subst_dshift.
  Definition ty_subst_up_shift := Loquat.CartesianUniverses.SubstLaws.ty_subst_up_shift.
  Definition tm_subst_up_shift := Loquat.CartesianUniverses.SubstLaws.tm_subst_up_shift.
  Definition csubst_csubst1 := Loquat.CartesianInterval.SyntaxLaws.csubst_csubst1.
  Definition ty_dsubst_dsubst1 := Loquat.CartesianUniverses.SyntaxLaws.ty_dsubst_dsubst1.
  Definition tm_dsubst_dsubst1 := Loquat.CartesianUniverses.SyntaxLaws.tm_dsubst_dsubst1.
  Definition ty_ren_dsubst1 := Loquat.CartesianUniverses.SyntaxLaws.ty_ren_dsubst1.
  Definition tm_ren_dsubst1 := Loquat.CartesianUniverses.SyntaxLaws.tm_ren_dsubst1.
  Definition ty_subst_dsubst1 := Loquat.CartesianUniverses.SubstLaws.ty_subst_dsubst1.
  Definition tm_subst_dsubst1 := Loquat.CartesianUniverses.SubstLaws.tm_subst_dsubst1.
  Definition tm_dsubst_fill := Loquat.CartesianUniverses.ComLaws.tm_dsubst_fill.
  Definition tm_ren_fill := Loquat.CartesianUniverses.ComLaws.tm_ren_fill.
  Definition tm_subst_fill := Loquat.CartesianUniverses.ComLaws.tm_subst_fill.
  Definition lam := Loquat.CartesianUniverses.Syntax.lam.
  Definition dshift_dim := Loquat.CartesianInterval.Syntax.dshift_dim.
  Definition dup_S sigma n := eq_refl (dup sigma (S n)).
  Definition dshift_dim_dvar n := eq_refl (dshift_dim (dvar n)).
  Definition dlift_def tau n := eq_refl (dlift tau n).
  Definition tm_dshift_var n := eq_refl (tm_dshift (var n)).
  Definition tm_dsubst_lam sigma t := eq_refl (tm_dsubst sigma (lam t)).
  Definition tm_ren_lam xi t := eq_refl (tm_ren xi (lam t)).
  Definition tm_subst_lam tau t := eq_refl (tm_subst tau (lam t)).
  Definition dsubst_up_shift := Loquat.CartesianInterval.SyntaxLaws.dsubst_up_shift.
  Definition TEl := Loquat.CartesianUniverses.Syntax.TEl.
  Definition cglue := Loquat.CartesianUniverses.Syntax.cglue.
  Definition coe := Loquat.CartesianUniverses.Syntax.coe.
  Definition dshift := Loquat.CartesianInterval.Syntax.dshift.
  Definition ty_dsubst_TEl sigma t := eq_refl (ty_dsubst sigma (TEl t)).
  Definition ty_ren_TEl xi t := eq_refl (ty_ren xi (TEl t)).
  Definition ty_subst_TEl tau t := eq_refl (ty_subst tau (TEl t)).
  Definition tm_dsubst_cglue sigma a t f b := eq_refl (tm_dsubst sigma (cglue a t f b)).
  Definition tm_ren_cglue xi a t f b := eq_refl (tm_ren xi (cglue a t f b)).
  Definition tm_subst_cglue tau a t f b := eq_refl (tm_subst tau (cglue a t f b)).
  Definition tm_dsubst_coe sigma A r r' b := eq_refl (tm_dsubst sigma (coe A r r' b)).
  Definition tm_ren_coe xi A r r' b := eq_refl (tm_ren xi (coe A r r' b)).
  Definition tm_subst_coe tau A r r' b := eq_refl (tm_subst tau (coe A r r' b)).
  Definition tm_dsubst_ext := Loquat.CartesianUniverses.SyntaxLaws.tm_dsubst_ext.
  Definition tm_dsubst_comp := Loquat.CartesianUniverses.SyntaxLaws.tm_dsubst_comp.
  Definition dup_shift_comp := Loquat.CartesianInterval.SyntaxLaws.dup_shift_comp.
  Definition tm_subst_ext := Loquat.CartesianUniverses.SubstLaws.tm_subst_ext.
  Definition up_dlift := Loquat.CartesianUniverses.ComLaws.up_dlift.
  Definition dlift_dup_shift := Loquat.CartesianUniverses.ComLaws.dlift_dup_shift.
  Definition tm_dsubst_subst := Loquat.CartesianUniverses.SubstLaws.tm_dsubst_subst.
End R.
