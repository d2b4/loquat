(** C2's row of the Kan equations of Σ and Π types after one
    elimination: the row of `RowComPathTyping.v`, with the computations
    of substitution of terms through [com], application, variables and
    [abort], and the laws, rules and lemmas that
    `LibCubical/ComPiSigmaStepsRow.v`'s [ComPiSigmaStepsJudgments]
    takes, each bound to C2's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each computation holds by [eq_refl].

    System: CartesianGlue. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianGlue Require ComPiSigmaTyping ContextLaws Renaming RowComPathTyping
  Syntax Typing.
From Loquat.LibCubical Require ComPiSigmaStepsRow.

Module R <: Loquat.LibCubical.ComPiSigmaStepsRow.ComPiSigmaStepsJudgments.
  Include Loquat.CartesianGlue.RowComPathTyping.R.
  Definition tm_subst1 := Loquat.CartesianGlue.Syntax.tm_subst1.
  Definition tm_subst1_def u t := eq_refl (tm_subst1 u t).
  Definition tm_subst_abort tau := eq_refl (tm_subst tau abort).
  Definition dlift_scons_S u n := eq_refl (dlift (scons u var) (S n)).
  Definition E_app_beta := Loquat.CartesianGlue.Typing.E_app_beta.
  Definition ren_ok_dshift := Loquat.CartesianGlue.ContextLaws.ren_ok_dshift.
  Definition has_ty_ren := Loquat.CartesianGlue.Renaming.has_ty_ren.
  Definition ty_dsubst1_subst1 := Loquat.CartesianGlue.ComPiSigmaTyping.ty_dsubst1_subst1.
  Definition has_ty_pi_body := Loquat.CartesianGlue.ComPiSigmaTyping.has_ty_pi_body.
  Definition com_sigma_parts := Loquat.CartesianGlue.ComPiSigmaTyping.com_sigma_parts.
End R.
