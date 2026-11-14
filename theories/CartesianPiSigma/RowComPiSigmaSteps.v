(** C1c's row of the Kan equations of Σ and Π types after one
    elimination: the row of `RowComPathTyping.v`, with the computations
    of substitution of terms through [com], application, variables and
    [abort], and the laws, rules and lemmas that
    `LibCubical/ComPiSigmaStepsRow.v`'s [ComPiSigmaStepsJudgments]
    takes, each bound to C1c's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each computation holds by [eq_refl].

    System: CartesianPiSigma. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianPiSigma Require ComPiSigmaTyping ContextLaws Induction Renaming
  RowComPathTyping SubstLaws Syntax SyntaxLaws Typing.
From Loquat.LibCubical Require ComPiSigmaStepsRow.

Module R <: Loquat.LibCubical.ComPiSigmaStepsRow.ComPiSigmaStepsJudgments.
  Include Loquat.CartesianPiSigma.RowComPathTyping.R.
  Definition tm_subst1 := Loquat.CartesianPiSigma.Syntax.tm_subst1.
  Definition tm_subst1_def u t := eq_refl (tm_subst1 u t).
  Definition tm_subst_com tau A r r' a t b :=
    eq_refl (tm_subst tau (com A r r' a t b)).
  Definition tm_subst_app tau t u := eq_refl (tm_subst tau (app t u)).
  Definition tm_subst_var tau n := eq_refl (tm_subst tau (var n)).
  Definition tm_subst_abort tau := eq_refl (tm_subst tau abort).
  Definition dlift_scons_S u n := eq_refl (dlift (scons u var) (S n)).
  Definition tm_subst_fill := Loquat.CartesianPiSigma.Induction.tm_subst_fill.
  Definition tm_subst_ext := Loquat.CartesianPiSigma.SubstLaws.tm_subst_ext.
  Definition tm_ren_dsubst1 := Loquat.CartesianPiSigma.SyntaxLaws.tm_ren_dsubst1.
  Definition E_app_beta := Loquat.CartesianPiSigma.Typing.E_app_beta.
  Definition E_fst_beta := Loquat.CartesianPiSigma.Typing.E_fst_beta.
  Definition E_snd_beta := Loquat.CartesianPiSigma.Typing.E_snd_beta.
  Definition ren_ok_dshift := Loquat.CartesianPiSigma.ContextLaws.ren_ok_dshift.
  Definition has_ty_ren := Loquat.CartesianPiSigma.Renaming.has_ty_ren.
  Definition ty_dsubst1_subst1 := Loquat.CartesianPiSigma.ComPiSigmaTyping.ty_dsubst1_subst1.
  Definition has_ty_pi_body := Loquat.CartesianPiSigma.ComPiSigmaTyping.has_ty_pi_body.
  Definition com_sigma_parts := Loquat.CartesianPiSigma.ComPiSigmaTyping.com_sigma_parts.
End R.
