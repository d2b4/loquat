(** C3's row of equal types of equivalences: the row of `RowTyping.v`,
    with the rules, laws and lemmas that the proofs of
    `LibCubical/EquivTypingRow.v` use, the fields of its module type
    [EquivJudgments], each bound to C3's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each definition holds by [eq_refl].

    System: CartesianCircle. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianCircle Require Renaming RowTyping SubstLaws Typing.
From Loquat.LibCubical Require EquivTypingRow.

Module R <: Loquat.LibCubical.EquivTypingRow.EquivJudgments.
  Include Loquat.CartesianCircle.RowTyping.R.
  Definition ty_subst1_var0_shift := Loquat.CartesianCircle.SubstLaws.ty_subst1_var0_shift.
  Definition TE_pi := Loquat.CartesianCircle.Typing.TE_pi.
  Definition TE_sigma := Loquat.CartesianCircle.Typing.TE_sigma.
  Definition wf_ty_weaken := Loquat.CartesianCircle.Renaming.wf_ty_weaken.
  Definition has_ty_weaken := Loquat.CartesianCircle.Renaming.has_ty_weaken.
  Definition ty_eq_weaken := Loquat.CartesianCircle.Renaming.ty_eq_weaken.
  Definition ty_eq_dshift := Loquat.CartesianCircle.Renaming.ty_eq_dshift.
End R.
