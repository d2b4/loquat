(** C4's row of the typing of Glue: the row of `RowTyping.v`, with
    C4's Glue types, single substitution, equivalences and their
    definitions, and the rules and laws that `LibCubical/GlueTyping.v`
    takes, the fields of `LibCubical/GlueTypingRow.v`'s
    [GlueJudgments], each bound to C4's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each definition holds by [eq_refl].

    System: CartesianUniverses. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianInterval Require Stability.
From Loquat.CartesianUniverses Require Equivalences IdentitySquare Inversion RowTyping Typing.
From Loquat.LibCubical Require GlueTypingRow.

Module R <: Loquat.LibCubical.GlueTypingRow.GlueJudgments.
  Include Loquat.CartesianUniverses.RowTyping.R.
  Definition ty_subst1 := Loquat.CartesianUniverses.Syntax.ty_subst1.
  Definition TGlue := Loquat.CartesianUniverses.Syntax.TGlue.
  Definition equiv := Loquat.CartesianUniverses.Equivalences.equiv.
  Definition equiv_snd T B :=
    TPi (ty_ren S B) (Loquat.CartesianUniverses.Equivalences.contractible
      (Loquat.CartesianUniverses.Equivalences.hfiber (ty_ren S (ty_ren S T)) (ty_ren S (ty_ren S B)) (var 1) (var 0))).
  Definition equiv_fun := Loquat.CartesianUniverses.Equivalences.equiv_fun.
  Definition equiv_def T B := eq_refl (equiv T B).
  Definition equiv_fun_def f := eq_refl (equiv_fun f).
  Definition cof_le_swap := Loquat.CartesianInterval.Stability.cof_le_swap.
  Definition ty_subst1_shift := Loquat.CartesianUniverses.IdentitySquare.ty_subst1_shift.
  Definition W_glue := Loquat.CartesianUniverses.Typing.W_glue.
  Definition T_app := Loquat.CartesianUniverses.Typing.T_app.
  Definition T_fst := Loquat.CartesianUniverses.Typing.T_fst.
  Definition TE_refl := Loquat.CartesianUniverses.Typing.TE_refl.
  Definition TE_glue := Loquat.CartesianUniverses.Typing.TE_glue.
  Definition E_app := Loquat.CartesianUniverses.Typing.E_app.
  Definition wf_glue_inv := Loquat.CartesianUniverses.Inversion.wf_glue_inv.
End R.
