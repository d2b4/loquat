(** C5's row of the typing of the identity equivalence: the row of
    `RowIdentityTyping.v`, with C5's identity equivalence and [is_equiv],
    their definitions, and the rules, laws and lemmas that the proofs of
    `LibCubical/IdentityEquivTypingRow.v` use, the fields of its module
    type [IdentityEquivJudgments], each bound to C5's own; its
    [equiv_def], by [eq_refl], is `RowEquivTyping.v`'s.
    `RowIsEquivTyping.v` extends it.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each definition holds by [eq_refl].

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require IdentityEquiv IdentitySquare IdentityTyping RowIdentityTyping.
From Loquat.LibCubical Require IdentityEquivTypingRow.

Module R <: Loquat.LibCubical.IdentityEquivTypingRow.IdentityEquivJudgments.
  Include Loquat.CartesianTarget.RowIdentityTyping.R.
  Definition is_equiv := Loquat.CartesianTarget.IdentityEquiv.is_equiv.
  Definition id_is_equiv := Loquat.CartesianTarget.IdentityEquiv.id_is_equiv.
  Definition id_equiv := Loquat.CartesianTarget.IdentityEquiv.id_equiv.
  Definition id_is_equiv_def A := eq_refl (id_is_equiv A).
  Definition id_equiv_def A := eq_refl (id_equiv A).
  Definition is_equiv_id_fun A := eq_refl (is_equiv A A id_fun).
  Definition ty_ren_pi2 := Loquat.CartesianTarget.IdentitySquare.ty_ren_pi2.
  Definition contraction_type_eq := Loquat.CartesianTarget.IdentitySquare.contraction_type_eq.
  Definition equiv_snd_id := Loquat.CartesianTarget.IdentitySquare.equiv_snd_id.
  Definition fibX_wf := Loquat.CartesianTarget.IdentityTyping.fibX_wf.
  Definition centre_typed := Loquat.CartesianTarget.IdentityTyping.centre_typed.
  Definition contraction_typed := Loquat.CartesianTarget.IdentityTyping.contraction_typed.
End R.
