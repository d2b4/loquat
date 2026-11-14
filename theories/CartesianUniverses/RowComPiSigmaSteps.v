(** C4's row of the Kan equations of Σ and Π types after one
    elimination: the row of `RowComPathTyping.v`, with the computations
    of substitution of terms through [com], application, variables and
    [abort], and the laws, rules and lemmas that
    `LibCubical/ComPiSigmaStepsRow.v`'s [ComPiSigmaStepsJudgments]
    takes, each bound to C4's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each computation holds by [eq_refl].

    System: CartesianUniverses. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianUniverses Require ComPiSigmaTyping ContextLaws Renaming
  RowComPathTyping SubstLaws Typing.
From Loquat.LibCubical Require ComPiSigmaStepsRow.

Module R <: Loquat.LibCubical.ComPiSigmaStepsRow.ComPiSigmaStepsJudgments.
  Include Loquat.CartesianUniverses.RowComPathTyping.R.
  Definition tm_subst_abort tau := eq_refl (tm_subst tau abort).
  Definition dlift_scons_S u n := eq_refl (dlift (scons u var) (S n)).
  Definition ty_subst_comp := Loquat.CartesianUniverses.SubstLaws.ty_subst_comp.
  Definition E_app_beta := Loquat.CartesianUniverses.Typing.E_app_beta.
  Definition ren_ok_dshift := Loquat.CartesianUniverses.ContextLaws.ren_ok_dshift.
  Definition has_ty_ren := Loquat.CartesianUniverses.Renaming.has_ty_ren.
  Definition ty_dsubst1_subst1 := Loquat.CartesianUniverses.ComPiSigmaTyping.ty_dsubst1_subst1.
  Definition has_ty_pi_body := Loquat.CartesianUniverses.ComPiSigmaTyping.has_ty_pi_body.
  Definition com_sigma_parts := Loquat.CartesianUniverses.ComPiSigmaTyping.com_sigma_parts.
End R.
