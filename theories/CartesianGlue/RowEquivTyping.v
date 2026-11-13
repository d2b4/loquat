(** C2's row of equal types of equivalences: the row of `RowTyping.v`,
    with C2's single substitution, contractible types, homotopy fibers
    and equivalences, their definitions, and the rules, laws and lemmas
    that `LibCubical/EquivTyping.v` takes, the fields of
    `LibCubical/EquivTypingRow.v`'s [EquivJudgments], each bound to C2's
    own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each definition holds by [eq_refl].

    System: CartesianGlue. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianGlue Require DimStability Equivalences Renaming RowTyping SubstLaws Syntax Typing.
From Loquat.LibCubical Require EquivTypingRow.

Module R <: Loquat.LibCubical.EquivTypingRow.EquivJudgments.
  Include Loquat.CartesianGlue.RowTyping.R.
  Definition ty_subst1 := Loquat.CartesianGlue.Syntax.ty_subst1.
  Definition contractible := Loquat.CartesianGlue.Equivalences.contractible.
  Definition hfiber := Loquat.CartesianGlue.Equivalences.hfiber.
  Definition equiv := Loquat.CartesianGlue.Equivalences.equiv.
  Definition wf_ctx := Loquat.CartesianGlue.Typing.wf_ctx.
  Definition ty_ren_pi xi A B := eq_refl (ty_ren xi (TPi A B)).
  Definition contractible_def A := eq_refl (contractible A).
  Definition hfiber_def T B f b := eq_refl (hfiber T B f b).
  Definition equiv_def T B := eq_refl (equiv T B).
  Definition ty_subst1_var0_shift := Loquat.CartesianGlue.SubstLaws.ty_subst1_var0_shift.
  Definition C_cons := Loquat.CartesianGlue.Typing.C_cons.
  Definition W_pi := Loquat.CartesianGlue.Typing.W_pi.
  Definition W_sigma := Loquat.CartesianGlue.Typing.W_sigma.
  Definition W_path := Loquat.CartesianGlue.Typing.W_path.
  Definition T_var := Loquat.CartesianGlue.Typing.T_var.
  Definition T_app := Loquat.CartesianGlue.Typing.T_app.
  Definition TE_pi := Loquat.CartesianGlue.Typing.TE_pi.
  Definition TE_sigma := Loquat.CartesianGlue.Typing.TE_sigma.
  Definition TE_path := Loquat.CartesianGlue.Typing.TE_path.
  Definition wf_ty_wf_ctx := Loquat.CartesianGlue.Renaming.wf_ty_wf_ctx.
  Definition wf_ty_dshift phi Gamma A (H : wf_ty phi Gamma A) :
    wf_ty (cshift_ctx phi) (dshift_ctx Gamma) (ty_dshift A) :=
    proj1 (proj2 Loquat.CartesianGlue.DimStability.judg_dsubst) _ _ _ H dshift.
  Definition wf_ty_weaken := Loquat.CartesianGlue.Renaming.wf_ty_weaken.
  Definition has_ty_weaken := Loquat.CartesianGlue.Renaming.has_ty_weaken.
  Definition ty_eq_weaken := Loquat.CartesianGlue.Renaming.ty_eq_weaken.
  Definition ty_eq_dshift := Loquat.CartesianGlue.Renaming.ty_eq_dshift.
End R.
