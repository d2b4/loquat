(** C5's row of equal types of equivalences: the row of `RowTyping.v`,
    with C5's single substitution, contractible types, homotopy fibers
    and equivalences, their definitions, and the rules, laws and lemmas
    that `LibCubical/EquivTyping.v` takes, the fields of
    `LibCubical/EquivTypingRow.v`'s [EquivJudgments], each bound to C5's
    own; its [equiv_def], by [eq_refl], meets
    `LibCubical/GlueTypingRow.v`'s too. `RowGlueTyping.v` extends it.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each definition holds by [eq_refl].

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require DimStability Equivalences Renaming RowTyping SubstLaws Syntax Typing.
From Loquat.LibCubical Require EquivTypingRow.

Module R <: Loquat.LibCubical.EquivTypingRow.EquivJudgments.
  Include Loquat.CartesianTarget.RowTyping.R.
  Definition ty_subst1 := Loquat.CartesianTarget.Syntax.ty_subst1.
  Definition contractible := Loquat.CartesianTarget.Equivalences.contractible.
  Definition hfiber := Loquat.CartesianTarget.Equivalences.hfiber.
  Definition equiv := Loquat.CartesianTarget.Equivalences.equiv.
  Definition wf_ctx := Loquat.CartesianTarget.Typing.wf_ctx.
  Definition ty_ren_pi xi A B := eq_refl (ty_ren xi (TPi A B)).
  Definition contractible_def A := eq_refl (contractible A).
  Definition hfiber_def T B f b := eq_refl (hfiber T B f b).
  Definition equiv_def T B := eq_refl (equiv T B).
  Definition ty_subst1_var0_shift := Loquat.CartesianTarget.SubstLaws.ty_subst1_var0_shift.
  Definition C_cons := Loquat.CartesianTarget.Typing.C_cons.
  Definition W_pi := Loquat.CartesianTarget.Typing.W_pi.
  Definition W_sigma := Loquat.CartesianTarget.Typing.W_sigma.
  Definition W_path := Loquat.CartesianTarget.Typing.W_path.
  Definition T_var := Loquat.CartesianTarget.Typing.T_var.
  Definition T_app := Loquat.CartesianTarget.Typing.T_app.
  Definition TE_pi := Loquat.CartesianTarget.Typing.TE_pi.
  Definition TE_sigma := Loquat.CartesianTarget.Typing.TE_sigma.
  Definition TE_path := Loquat.CartesianTarget.Typing.TE_path.
  Definition wf_ty_wf_ctx := Loquat.CartesianTarget.Renaming.wf_ty_wf_ctx.
  Definition wf_ty_dshift := Loquat.CartesianTarget.DimStability.wf_ty_dshift.
  Definition wf_ty_weaken := Loquat.CartesianTarget.Renaming.wf_ty_weaken.
  Definition has_ty_weaken := Loquat.CartesianTarget.Renaming.has_ty_weaken.
  Definition ty_eq_weaken := Loquat.CartesianTarget.Renaming.ty_eq_weaken.
  Definition ty_eq_dshift := Loquat.CartesianTarget.Renaming.ty_eq_dshift.
End R.
