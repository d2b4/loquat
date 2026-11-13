(** C5's row of the typing of [is_equiv]: the row of
    `RowGlueTyping.v`, with C5's universes, contractible types,
    homotopy fibers, the identity equivalence and [is_equiv], their
    definitions, and the rules, laws and lemmas that
    `LibCubical/IsEquivTyping.v` takes, the fields of
    `LibCubical/IsEquivTypingRow.v`'s [IsEquivJudgments], each bound to
    C5's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each definition holds by [eq_refl].

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.LibRen Require Import Renamings.
From Loquat.CartesianTarget Require EquivTyping Equivalences Functionality IdentityEquiv
  IdentityEquivTyping IdentitySquare Inversion Renaming RowGlueTyping Syntax Typing.
From Loquat.LibCubical Require IsEquivTypingRow.

Module R <: Loquat.LibCubical.IsEquivTypingRow.IsEquivJudgments.
  Include Loquat.CartesianTarget.RowGlueTyping.R.
  Definition tm_subst1 := Loquat.CartesianTarget.Syntax.tm_subst1.
  Definition TU := Loquat.CartesianTarget.Syntax.TU.
  Definition contractible := Loquat.CartesianTarget.Equivalences.contractible.
  Definition hfiber := Loquat.CartesianTarget.Equivalences.hfiber.
  Definition is_equiv := Loquat.CartesianTarget.IdentityEquiv.is_equiv.
  Definition id_fun := Loquat.CartesianTarget.IdentityEquiv.id_fun.
  Definition id_is_equiv := Loquat.CartesianTarget.IdentityEquiv.id_is_equiv.
  Definition wf_ctx := Loquat.CartesianTarget.Typing.wf_ctx.
  Definition ty_ren_pi xi A B := eq_refl (ty_ren xi (TPi A B)).
  Definition ty_ren_U xi l := eq_refl (ty_ren xi (TU l)).
  Definition is_equiv_def T B f := eq_refl (is_equiv T B f).
  Definition equiv_is_equiv T B := eq_refl (equiv T B).
  Definition is_equiv_subst1 := Loquat.CartesianTarget.IdentitySquare.is_equiv_subst1.
  Definition is_equiv_El_subst1 := Loquat.CartesianTarget.IdentitySquare.is_equiv_El_subst1.
  Definition id_is_equiv_El_subst1 := Loquat.CartesianTarget.IdentitySquare.id_is_equiv_El_subst1.
  Definition C_cons := Loquat.CartesianTarget.Typing.C_cons.
  Definition W_U := Loquat.CartesianTarget.Typing.W_U.
  Definition W_El := Loquat.CartesianTarget.Typing.W_El.
  Definition T_var := Loquat.CartesianTarget.Typing.T_var.
  Definition T_pair := Loquat.CartesianTarget.Typing.T_pair.
  Definition TE_pi := Loquat.CartesianTarget.Typing.TE_pi.
  Definition TE_trans := Loquat.CartesianTarget.Typing.TE_trans.
  Definition wf_ty_wf_ctx := Loquat.CartesianTarget.EquivTyping.wf_ty_wf_ctx.
  Definition has_ty_wf_ctx := proj1 (proj2 (proj2 Loquat.CartesianTarget.EquivTyping.judg_wf_ctx)).
  Definition wf_sigma_inv := Loquat.CartesianTarget.Inversion.wf_sigma_inv.
  Definition wf_ty_weaken := Loquat.CartesianTarget.Renaming.wf_ty_weaken.
  Definition has_ty_weaken := Loquat.CartesianTarget.Renaming.has_ty_weaken.
  Definition ty_eq_weaken := Loquat.CartesianTarget.EquivTyping.ty_eq_weaken.
  Definition wf_ty_subst1 := Loquat.CartesianTarget.Inversion.wf_ty_subst1.
  Definition ty_eq_subst1_arg := Loquat.CartesianTarget.Functionality.ty_eq_subst1_arg.
  Definition tm_eq_subst1_arg := Loquat.CartesianTarget.Functionality.tm_eq_subst1_arg.
  Definition contractible_eq := Loquat.CartesianTarget.EquivTyping.contractible_eq.
  Definition hfiber_wf := Loquat.CartesianTarget.EquivTyping.hfiber_wf.
  Definition hfiber_eq := Loquat.CartesianTarget.EquivTyping.hfiber_eq.
  Definition equiv_wf := Loquat.CartesianTarget.IdentityEquivTyping.equiv_wf.
  Definition id_is_equiv_typed := Loquat.CartesianTarget.IdentityEquivTyping.id_is_equiv_typed.
End R.
