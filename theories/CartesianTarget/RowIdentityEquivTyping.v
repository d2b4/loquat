(** C5's row of the typing of the identity equivalence: the row of
    `RowGlueTyping.v`, with C5's identity equivalence and [is_equiv],
    their definitions, and the rules, laws and lemmas that
    `LibCubical/IdentityEquivTyping.v` takes, the fields of
    `LibCubical/IdentityEquivTypingRow.v`'s [IdentityEquivJudgments],
    each bound to C5's own; its [equiv_def], by [eq_refl], is
    `RowEquivTyping.v`'s. `RowIsEquivTyping.v` extends it.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each definition holds by [eq_refl].

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require EquivTyping IdentityEquiv IdentitySquare IdentityTyping
  Inversion RowGlueTyping Typing.
From Loquat.LibCubical Require IdentityEquivTypingRow.

Module R <: Loquat.LibCubical.IdentityEquivTypingRow.IdentityEquivJudgments.
  Include Loquat.CartesianTarget.RowGlueTyping.R.
  Definition is_equiv := Loquat.CartesianTarget.IdentityEquiv.is_equiv.
  Definition id_fun := Loquat.CartesianTarget.IdentityEquiv.id_fun.
  Definition id_is_equiv := Loquat.CartesianTarget.IdentityEquiv.id_is_equiv.
  Definition centre := Loquat.CartesianTarget.IdentityEquiv.centre.
  Definition contraction := Loquat.CartesianTarget.IdentityEquiv.contraction.
  Definition id_equiv := Loquat.CartesianTarget.IdentityEquiv.id_equiv.
  Definition id_is_equiv_def A := eq_refl (id_is_equiv A).
  Definition id_equiv_def A := eq_refl (id_equiv A).
  Definition is_equiv_id_fun A := eq_refl (is_equiv A A id_fun).
  Definition ty_ren_pi2 := Loquat.CartesianTarget.IdentityTyping.ty_ren_pi2.
  Definition contraction_type_eq := Loquat.CartesianTarget.IdentityTyping.contraction_type_eq.
  Definition equiv_snd_id := Loquat.CartesianTarget.IdentityTyping.equiv_snd_id.
  Definition T_lam := Loquat.CartesianTarget.Typing.T_lam.
  Definition id_fun_typed := Loquat.CartesianTarget.IdentitySquare.id_fun_typed.
  Definition fibX_wf := Loquat.CartesianTarget.IdentityTyping.fibX_wf.
  Definition centre_typed := Loquat.CartesianTarget.IdentityTyping.centre_typed.
  Definition contraction_typed := Loquat.CartesianTarget.IdentityTyping.contraction_typed.
  Definition T_pair := Loquat.CartesianTarget.Typing.T_pair.
  Definition wf_sigma_inv := Loquat.CartesianTarget.Inversion.wf_sigma_inv.
  Definition hfiber_wf := Loquat.CartesianTarget.EquivTyping.hfiber_wf.
End R.
