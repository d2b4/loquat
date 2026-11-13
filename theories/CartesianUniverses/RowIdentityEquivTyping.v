(** C4's row of the typing of the identity equivalence: the row of
    `RowGlueTyping.v`, with C4's contractible types, homotopy fibers,
    the identity equivalence and [is_equiv], their definitions, and the
    rules, laws and lemmas that `LibCubical/IdentityEquivTyping.v`
    takes, the fields of `LibCubical/IdentityEquivTypingRow.v`'s
    [IdentityEquivJudgments], each bound to C4's own; its
    [equiv_def], by [eq_refl], is `RowGlueTyping.v`'s.
    `RowIsEquivTyping.v` extends it.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each definition holds by [eq_refl].

    System: CartesianUniverses. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianUniverses Require DimStability EquivTyping Equivalences IdentityEquiv
  IdentitySquare IdentityTyping Inversion Renaming RowGlueTyping Typing.
From Loquat.LibCubical Require IdentityEquivTypingRow.

Module R <: Loquat.LibCubical.IdentityEquivTypingRow.IdentityEquivJudgments.
  Include Loquat.CartesianUniverses.RowGlueTyping.R.
  Definition contractible := Loquat.CartesianUniverses.Equivalences.contractible.
  Definition hfiber := Loquat.CartesianUniverses.Equivalences.hfiber.
  Definition is_equiv := Loquat.CartesianUniverses.IdentityEquiv.is_equiv.
  Definition id_fun := Loquat.CartesianUniverses.IdentityEquiv.id_fun.
  Definition id_is_equiv := Loquat.CartesianUniverses.IdentityEquiv.id_is_equiv.
  Definition wf_ctx := Loquat.CartesianUniverses.Typing.wf_ctx.
  Definition centre := Loquat.CartesianUniverses.IdentityEquiv.centre.
  Definition contraction := Loquat.CartesianUniverses.IdentityEquiv.contraction.
  Definition id_equiv := Loquat.CartesianUniverses.IdentityEquiv.id_equiv.
  Definition contractible_def A := eq_refl (contractible A).
  Definition id_is_equiv_def A := eq_refl (id_is_equiv A).
  Definition id_equiv_def A := eq_refl (id_equiv A).
  Definition is_equiv_id_fun A := eq_refl (is_equiv A A id_fun).
  Definition ty_ren_pi2 := Loquat.CartesianUniverses.IdentityTyping.ty_ren_pi2.
  Definition contraction_type_eq := Loquat.CartesianUniverses.IdentityTyping.contraction_type_eq.
  Definition equiv_snd_id := Loquat.CartesianUniverses.IdentityTyping.equiv_snd_id.
  Definition W_pi := Loquat.CartesianUniverses.Typing.W_pi.
  Definition W_sigma := Loquat.CartesianUniverses.Typing.W_sigma.
  Definition W_path := Loquat.CartesianUniverses.Typing.W_path.
  Definition T_lam := Loquat.CartesianUniverses.Typing.T_lam.
  Definition wf_ty_dshift := Loquat.CartesianUniverses.DimStability.wf_ty_dshift.
  Definition id_fun_typed := Loquat.CartesianUniverses.IdentitySquare.id_fun_typed.
  Definition fibX_wf := Loquat.CartesianUniverses.IdentityTyping.fibX_wf.
  Definition centre_typed := Loquat.CartesianUniverses.IdentityTyping.centre_typed.
  Definition contraction_typed := Loquat.CartesianUniverses.IdentityTyping.contraction_typed.
  Definition C_cons := Loquat.CartesianUniverses.Typing.C_cons.
  Definition T_var := Loquat.CartesianUniverses.Typing.T_var.
  Definition T_pair := Loquat.CartesianUniverses.Typing.T_pair.
  Definition wf_ty_wf_ctx := Loquat.CartesianUniverses.EquivTyping.wf_ty_wf_ctx.
  Definition wf_ty_weaken := Loquat.CartesianUniverses.Renaming.wf_ty_weaken.
  Definition wf_sigma_inv := Loquat.CartesianUniverses.Inversion.wf_sigma_inv.
  Definition hfiber_wf := Loquat.CartesianUniverses.EquivTyping.hfiber_wf.
End R.
