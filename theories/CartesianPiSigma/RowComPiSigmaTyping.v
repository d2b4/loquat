(** C1c's row of the typing of the Kan equations of Σ and Π types:
    the row of `RowFillTyping.v`, with the computations of dimension
    substitution through Π and Σ types and their terms, the definitions
    of [com_sigma] and [com_pi], and the laws, rules and lemmas that
    `LibCubical/ComPiSigmaTypingRow.v`'s [ComPiSigmaJudgments] takes,
    each bound to C1c's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each definition or computation holds
    by [eq_refl].

    System: CartesianPiSigma. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianPiSigma Require ContextLaws DimStability FillTyping Functionality
  Injectivity Renaming RowFillTyping SubstLaws Syntax SyntaxLaws Typing.
From Loquat.LibRen Require Renamings.
From Loquat.LibCubical Require ComPiSigmaTypingRow.

Module R <: Loquat.LibCubical.ComPiSigmaTypingRow.ComPiSigmaJudgments.
  Include Loquat.CartesianPiSigma.RowFillTyping.R.
  Definition up_ren := Loquat.LibRen.Renamings.up_ren.
  Definition ty_subst1 := Loquat.CartesianPiSigma.Syntax.ty_subst1.
  Definition TPi := Loquat.CartesianPiSigma.Syntax.TPi.
  Definition TSigma := Loquat.CartesianPiSigma.Syntax.TSigma.
  Definition app := Loquat.CartesianPiSigma.Syntax.app.
  Definition pair := Loquat.CartesianPiSigma.Syntax.pair.
  Definition fst := Loquat.CartesianPiSigma.Syntax.fst.
  Definition snd := Loquat.CartesianPiSigma.Syntax.snd.
  Definition com_pi := Loquat.CartesianPiSigma.Typing.com_pi.
  Definition ren_ok := Loquat.CartesianPiSigma.ContextLaws.ren_ok.
  Definition ty_dsubst_subst1 := Loquat.CartesianPiSigma.SubstLaws.ty_dsubst_subst1.
  Definition ty_subst_ext := Loquat.CartesianPiSigma.SubstLaws.ty_subst_ext.
  Definition ty_ren_dsubst1 := Loquat.CartesianPiSigma.SyntaxLaws.ty_ren_dsubst1.
  Definition C_cons := Loquat.CartesianPiSigma.Typing.C_cons.
  Definition T_app := Loquat.CartesianPiSigma.Typing.T_app.
  Definition T_pair := Loquat.CartesianPiSigma.Typing.T_pair.
  Definition wf_pi_inv := Loquat.CartesianPiSigma.Injectivity.wf_pi_inv.
  Definition wf_sigma_inv := Loquat.CartesianPiSigma.Injectivity.wf_sigma_inv.
  Definition wf_ctx_dshift_cofs := Loquat.CartesianPiSigma.DimStability.wf_ctx_dshift.
  Definition wf_ctx_cof_weaken := Loquat.CartesianPiSigma.Renaming.wf_ctx_cof_weaken.
  Definition ren_ok_shift := Loquat.CartesianPiSigma.ContextLaws.ren_ok_shift.
  Definition wf_ty_ren := Loquat.CartesianPiSigma.Renaming.wf_ty_ren.
  Definition ty_eq_subst1_arg := Loquat.CartesianPiSigma.Functionality.ty_eq_subst1_arg.
  Definition lam := Loquat.CartesianPiSigma.Syntax.lam.
  Definition com_sigma := Loquat.CartesianPiSigma.Typing.com_sigma.
  Definition ty_subst1_def u C := eq_refl (ty_subst1 u C).
  Definition up_ren_0 xi := eq_refl (up_ren xi 0).
  Definition up_ren_S xi n := eq_refl (up_ren xi (S n)).
  Definition cshift_ctx_cons a phi := eq_refl (cshift_ctx (a :: phi)).
  Definition dshift_ctx_cons A Gamma := eq_refl (dshift_ctx (A :: Gamma)).
  Definition ty_dsubst1_pi r A B := eq_refl (ty_dsubst1 r (TPi A B)).
  Definition ty_dsubst1_sigma r A B := eq_refl (ty_dsubst1 r (TSigma A B)).
  Definition tm_dsubst1_app r t u := eq_refl (tm_dsubst1 r (app t u)).
  Definition tm_dsubst1_fst r t := eq_refl (tm_dsubst1 r (fst t)).
  Definition tm_dsubst1_snd r t := eq_refl (tm_dsubst1 r (snd t)).
  Definition ty_ren_pi xi A B := eq_refl (ty_ren xi (TPi A B)).
  Definition com_sigma_def A B r r' a t b := eq_refl (com_sigma A B r r' a t b).
  Definition com_pi_def A B r r' a t b := eq_refl (com_pi A B r r' a t b).
  Definition tm_dsubst1_ren xi r t :=
    Loquat.CartesianPiSigma.SyntaxLaws.tm_dsubst_ren t (dscons r dvar) xi.
  Definition ty_subst1_var0_shift := Loquat.CartesianPiSigma.SubstLaws.ty_subst1_var0_shift.
  Definition T_lam_wf phi Gamma A B t (HA : wf_ty phi Gamma A) (_ : wf_ty phi (A :: Gamma) B) :=
    Loquat.CartesianPiSigma.Typing.T_lam phi Gamma A B t HA.
  Definition T_fst := Loquat.CartesianPiSigma.Typing.T_fst.
  Definition T_snd := Loquat.CartesianPiSigma.Typing.T_snd.
  Definition TE_refl := Loquat.CartesianPiSigma.Typing.TE_refl.
  Definition TE_trans := Loquat.CartesianPiSigma.Typing.TE_trans.
  Definition E_app := Loquat.CartesianPiSigma.Typing.E_app.
  Definition E_fst := Loquat.CartesianPiSigma.Typing.E_fst.
  Definition E_snd := Loquat.CartesianPiSigma.Typing.E_snd.
  Definition wf_ty_cof_cons := Loquat.CartesianPiSigma.Injectivity.wf_ty_cof_cons.
  Definition wf_ty_dsubst1 := Loquat.CartesianPiSigma.DimStability.wf_ty_dsubst1.
  Definition has_ty_dsubst1 := Loquat.CartesianPiSigma.DimStability.has_ty_dsubst1.
  Definition wf_ty_weaken := Loquat.CartesianPiSigma.Renaming.wf_ty_weaken.
  Definition has_ty_weaken := Loquat.CartesianPiSigma.Renaming.has_ty_weaken.
  Definition ren_ok_up := Loquat.CartesianPiSigma.Renaming.ren_ok_up.
  Definition tm_eq_ren := Loquat.CartesianPiSigma.Renaming.tm_eq_ren.
  Definition wf_ty_subst1 := Loquat.CartesianPiSigma.Injectivity.wf_ty_subst1.
  Definition has_ty_fill := Loquat.CartesianPiSigma.FillTyping.has_ty_fill.
  Definition fill_tube := Loquat.CartesianPiSigma.FillTyping.fill_tube.
  Definition fill_base := Loquat.CartesianPiSigma.FillTyping.fill_base.
  Definition kan_ok_coe := Loquat.CartesianPiSigma.FillTyping.kan_ok_coe.
  Definition has_ty_coe := Loquat.CartesianPiSigma.FillTyping.has_ty_coe.
End R.
