(** C5's row of the typing of the identity equivalence: the row of
    `RowGlueTyping.v`, with C5's contractible types, homotopy fibers,
    the identity equivalence and [is_equiv], their definitions, and the
    rules, laws and lemmas that `LibCubical/IdentityEquivTyping.v`
    takes, the fields of `LibCubical/IdentityEquivTypingRow.v`'s
    [IdentityEquivJudgments], each bound to C5's own; its
    [equiv_def], by [eq_refl], is `RowGlueTyping.v`'s.
    `RowIsEquivTyping.v` extends it.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each definition holds by [eq_refl].

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require DimStability EquivTyping Equivalences IdentityEquiv
  IdentitySquare IdentityTyping Inversion Renaming RowGlueTyping Typing.
From Loquat.LibCubical Require IdentityEquivTypingRow.

Module R <: Loquat.LibCubical.IdentityEquivTypingRow.IdentityEquivJudgments.
  Include Loquat.CartesianTarget.RowGlueTyping.R.
  Definition contractible := Loquat.CartesianTarget.Equivalences.contractible.
  Definition hfiber := Loquat.CartesianTarget.Equivalences.hfiber.
  Definition is_equiv := Loquat.CartesianTarget.IdentityEquiv.is_equiv.
  Definition id_fun := Loquat.CartesianTarget.IdentityEquiv.id_fun.
  Definition id_is_equiv := Loquat.CartesianTarget.IdentityEquiv.id_is_equiv.
  Definition wf_ctx := Loquat.CartesianTarget.Typing.wf_ctx.
  Definition centre := Loquat.CartesianTarget.IdentityEquiv.centre.
  Definition contraction := Loquat.CartesianTarget.IdentityEquiv.contraction.
  Definition id_equiv := Loquat.CartesianTarget.IdentityEquiv.id_equiv.
  Definition contractible_def A := eq_refl (contractible A).
  Definition id_is_equiv_def A := eq_refl (id_is_equiv A).
  Definition id_equiv_def A := eq_refl (id_equiv A).
  Definition is_equiv_id_fun A := eq_refl (is_equiv A A id_fun).
  Definition ty_ren_pi2 := Loquat.CartesianTarget.IdentityTyping.ty_ren_pi2.
  Definition contraction_type_eq := Loquat.CartesianTarget.IdentityTyping.contraction_type_eq.
  Definition equiv_snd_id := Loquat.CartesianTarget.IdentityTyping.equiv_snd_id.
  Definition W_pi := Loquat.CartesianTarget.Typing.W_pi.
  Definition W_sigma := Loquat.CartesianTarget.Typing.W_sigma.
  Definition W_path := Loquat.CartesianTarget.Typing.W_path.
  Definition T_lam := Loquat.CartesianTarget.Typing.T_lam.
  Definition wf_ty_dshift := Loquat.CartesianTarget.DimStability.wf_ty_dshift.
  Definition id_fun_typed := Loquat.CartesianTarget.IdentitySquare.id_fun_typed.
  Definition fibX_wf := Loquat.CartesianTarget.IdentityTyping.fibX_wf.
  Definition centre_typed := Loquat.CartesianTarget.IdentityTyping.centre_typed.
  Definition contraction_typed := Loquat.CartesianTarget.IdentityTyping.contraction_typed.
  Definition C_cons := Loquat.CartesianTarget.Typing.C_cons.
  Definition T_var := Loquat.CartesianTarget.Typing.T_var.
  Definition T_pair := Loquat.CartesianTarget.Typing.T_pair.
  Definition wf_ty_wf_ctx := Loquat.CartesianTarget.EquivTyping.wf_ty_wf_ctx.
  Definition wf_ty_weaken := Loquat.CartesianTarget.Renaming.wf_ty_weaken.
  Definition wf_sigma_inv := Loquat.CartesianTarget.Inversion.wf_sigma_inv.
  Definition hfiber_wf := Loquat.CartesianTarget.EquivTyping.hfiber_wf.
End R.
