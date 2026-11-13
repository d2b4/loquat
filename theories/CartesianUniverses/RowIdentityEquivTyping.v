(** C4's row of the typing of the identity equivalence: the row of
    `RowGlueTyping.v`, with C4's identity equivalence and [is_equiv],
    their definitions, and the rules, laws and lemmas that
    `LibCubical/IdentityEquivTyping.v` takes, the fields of
    `LibCubical/IdentityEquivTypingRow.v`'s [IdentityEquivJudgments],
    each bound to C4's own; its [equiv_def], by [eq_refl], is
    `RowEquivTyping.v`'s. `RowIsEquivTyping.v` extends it.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each definition holds by [eq_refl].

    System: CartesianUniverses. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianUniverses Require EquivTyping IdentityEquiv IdentitySquare IdentityTyping
  Inversion RowGlueTyping Typing.
From Loquat.LibCubical Require IdentityEquivTypingRow.

Module R <: Loquat.LibCubical.IdentityEquivTypingRow.IdentityEquivJudgments.
  Include Loquat.CartesianUniverses.RowGlueTyping.R.
  Definition is_equiv := Loquat.CartesianUniverses.IdentityEquiv.is_equiv.
  Definition id_fun := Loquat.CartesianUniverses.IdentityEquiv.id_fun.
  Definition id_is_equiv := Loquat.CartesianUniverses.IdentityEquiv.id_is_equiv.
  Definition centre := Loquat.CartesianUniverses.IdentityEquiv.centre.
  Definition contraction := Loquat.CartesianUniverses.IdentityEquiv.contraction.
  Definition id_equiv := Loquat.CartesianUniverses.IdentityEquiv.id_equiv.
  Definition id_is_equiv_def A := eq_refl (id_is_equiv A).
  Definition id_equiv_def A := eq_refl (id_equiv A).
  Definition is_equiv_id_fun A := eq_refl (is_equiv A A id_fun).
  Definition ty_ren_pi2 := Loquat.CartesianUniverses.IdentityTyping.ty_ren_pi2.
  Definition contraction_type_eq := Loquat.CartesianUniverses.IdentityTyping.contraction_type_eq.
  Definition equiv_snd_id := Loquat.CartesianUniverses.IdentityTyping.equiv_snd_id.
  Definition T_lam := Loquat.CartesianUniverses.Typing.T_lam.
  Definition id_fun_typed := Loquat.CartesianUniverses.IdentitySquare.id_fun_typed.
  Definition fibX_wf := Loquat.CartesianUniverses.IdentityTyping.fibX_wf.
  Definition centre_typed := Loquat.CartesianUniverses.IdentityTyping.centre_typed.
  Definition contraction_typed := Loquat.CartesianUniverses.IdentityTyping.contraction_typed.
  Definition T_pair := Loquat.CartesianUniverses.Typing.T_pair.
  Definition wf_sigma_inv := Loquat.CartesianUniverses.Inversion.wf_sigma_inv.
  Definition hfiber_wf := Loquat.CartesianUniverses.EquivTyping.hfiber_wf.
End R.
