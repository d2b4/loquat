(** C4's row of the instances of judgments by a unifier: the row of
    `RowEquivTyping.v` (since 2026-11-13; of `RowTyping.v` before), with
    C1a's entailed unifiers and least cofibrations, C4's substitutions
    of term variables, and the rules, laws and lemmas that
    `LibCubical/UnifierInst.v` takes, the fields of
    `LibCubical/CtxConvRow.v`'s [CtxConvJudgments], each bound to C4's
    own. `RowKanTyping.v` extends it.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each definition holds by [eq_refl].

    System: CartesianUniverses. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianInterval Require Unifiers Unify.
From Loquat.CartesianUniverses Require CofStability ContextLaws DimConv Renaming
  RowEquivTyping Substitution.
From Loquat.LibCubical Require CtxConvRow.

Module R <: Loquat.LibCubical.CtxConvRow.CtxConvJudgments.
  Include Loquat.CartesianUniverses.RowEquivTyping.R.
  Definition entails_unifier := Loquat.CartesianInterval.Unify.entails_unifier.
  Definition ty_eq_dsubst_conv := Loquat.CartesianUniverses.DimConv.ty_eq_dsubst_conv.
  Definition subst_ok := Loquat.CartesianUniverses.Substitution.subst_ok.
  Definition cof_le_nil := Loquat.CartesianInterval.Unifiers.cof_le_nil.
  Definition subst_ok_def phi tau Gamma Delta := eq_refl (subst_ok phi tau Gamma Delta).
  Definition in_ctx_dsubst_inv := Loquat.CartesianUniverses.ContextLaws.in_ctx_dsubst_inv.
  Definition in_ctx_wf := Loquat.CartesianUniverses.Renaming.in_ctx_wf.
  Definition ty_eq_cof_le := proj1 (proj2 (proj2 (proj2 Loquat.CartesianUniverses.CofStability.judg_cof_le))).
  Definition has_ty_subst := proj1 (proj2 (proj2 Loquat.CartesianUniverses.Substitution.judg_subst)).
  Definition ty_eq_subst := proj1 (proj2 (proj2 (proj2 Loquat.CartesianUniverses.Substitution.judg_subst))).
  Definition tm_eq_subst := proj2 (proj2 (proj2 (proj2 Loquat.CartesianUniverses.Substitution.judg_subst))).
End R.
