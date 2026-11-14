(** C2's row of equal types of equivalences: the row of `RowTyping.v`,
    with the rules, laws and lemmas that the proofs of
    `LibCubical/EquivTypingRow.v` use, the fields of its module type
    [EquivJudgments], each bound to C2's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each definition holds by [eq_refl].

    System: CartesianGlue. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianGlue Require Renaming RowTyping SubstLaws Typing.
From Loquat.LibCubical Require EquivTypingRow.

Module R <: Loquat.LibCubical.EquivTypingRow.EquivJudgments.
  Include Loquat.CartesianGlue.RowTyping.R.
  Definition ty_subst1_var0_shift := Loquat.CartesianGlue.SubstLaws.ty_subst1_var0_shift.
  Definition TE_pi := Loquat.CartesianGlue.Typing.TE_pi.
  Definition TE_sigma := Loquat.CartesianGlue.Typing.TE_sigma.
  Definition wf_ty_weaken := Loquat.CartesianGlue.Renaming.wf_ty_weaken.
  Definition has_ty_weaken := Loquat.CartesianGlue.Renaming.has_ty_weaken.
  Definition ty_eq_weaken := Loquat.CartesianGlue.Renaming.ty_eq_weaken.
  Definition ty_eq_dshift := Loquat.CartesianGlue.Renaming.ty_eq_dshift.
End R.
