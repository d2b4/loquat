(** C2's row of the typing of the Kan equations of Σ and Π types:
    the row of `RowComGlueTyping.v`, with the computations of dimension
    substitution through Π and Σ types and their terms, the definitions
    of [com_sigma] and [com_pi], and the laws, rules and lemmas that
    `LibCubical/ComPiSigmaTypingRow.v`'s [ComPiSigmaJudgments] takes,
    each bound to C2's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each definition or computation holds
    by [eq_refl].

    System: CartesianGlue. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianGlue Require CofStability ContextLaws DimStability FillTyping
  Injectivity Renaming RowComGlueTyping SubstLaws Syntax SyntaxLaws Typing.
From Loquat.LibRen Require Renamings.
From Loquat.LibCubical Require ComPiSigmaTypingRow.

Module R <: Loquat.LibCubical.ComPiSigmaTypingRow.ComPiSigmaJudgments.
  Include Loquat.CartesianGlue.RowComGlueTyping.R.
  Definition up_ren := Loquat.LibRen.Renamings.up_ren.
  Definition lam := Loquat.CartesianGlue.Syntax.lam.
  Definition com_sigma := Loquat.CartesianGlue.Typing.com_sigma.
  Definition com_pi := Loquat.CartesianGlue.Typing.com_pi.
  Definition ren_ok := Loquat.CartesianGlue.ContextLaws.ren_ok.
  Definition ty_dsubst_subst1 := Loquat.CartesianGlue.SubstLaws.ty_dsubst_subst1.
  Definition TE_trans := Loquat.CartesianGlue.Typing.TE_trans.
  Definition wf_pi_inv := Loquat.CartesianGlue.Injectivity.wf_pi_inv.
  Definition wf_ctx_dshift_cofs := Loquat.CartesianGlue.DimStability.wf_ctx_dshift.
  Definition wf_ctx_cof_weaken := Loquat.CartesianGlue.Renaming.wf_ctx_cof_weaken.
  Definition wf_ty_cof_cons := Loquat.CartesianGlue.CofStability.wf_ty_cof_cons.
  Definition ren_ok_shift := Loquat.CartesianGlue.ContextLaws.ren_ok_shift.
  Definition wf_ty_ren := Loquat.CartesianGlue.Renaming.wf_ty_ren.
  Definition tm_eq_ren := Loquat.CartesianGlue.Renaming.tm_eq_ren.
  Definition up_ren_0 xi := eq_refl (up_ren xi 0).
  Definition up_ren_S xi n := eq_refl (up_ren xi (S n)).
  Definition dshift_ctx_cons A Gamma := eq_refl (dshift_ctx (A :: Gamma)).
  Definition ty_dsubst1_pi r A B := eq_refl (ty_dsubst1 r (TPi A B)).
  Definition ty_dsubst1_sigma r A B := eq_refl (ty_dsubst1 r (TSigma A B)).
  Definition tm_dsubst1_app r t u := eq_refl (tm_dsubst1 r (app t u)).
  Definition tm_dsubst1_fst r t := eq_refl (tm_dsubst1 r (fst t)).
  Definition tm_dsubst1_snd r t := eq_refl (tm_dsubst1 r (snd t)).
  Definition com_sigma_def A B r r' a t b := eq_refl (com_sigma A B r r' a t b).
  Definition com_pi_def A B r r' a t b := eq_refl (com_pi A B r r' a t b).
  Definition tm_dsubst1_ren xi r t :=
    Loquat.CartesianGlue.SyntaxLaws.tm_dsubst_ren t (dscons r dvar) xi.
  Definition T_lam_wf phi Gamma A B t (HA : wf_ty phi Gamma A) (_ : wf_ty phi (A :: Gamma) B) :=
    Loquat.CartesianGlue.Typing.T_lam phi Gamma A B t HA.
  Definition ren_ok_up := Loquat.CartesianGlue.Renaming.ren_ok_up.
  Definition wf_ty_subst1 := Loquat.CartesianGlue.Injectivity.wf_ty_subst1.
  Definition kan_ok_coe := Loquat.CartesianGlue.FillTyping.kan_ok_coe.
  Definition has_ty_coe := Loquat.CartesianGlue.FillTyping.has_ty_coe.
End R.
