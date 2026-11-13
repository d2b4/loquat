(** C5's row of the typing of Glue: the row of `RowTyping.v`, with
    C5's Glue types, single substitution, equivalences and their
    definitions, and the rules and laws that `LibCubical/GlueTyping.v`
    takes, the fields of `LibCubical/GlueTypingRow.v`'s
    [GlueJudgments], each bound to C5's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each definition holds by [eq_refl].

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianInterval_Conj Require Stability.
From Loquat.CartesianTarget Require Equivalences IdentitySquare Inversion RowTyping Typing.
From Loquat.LibCubical Require GlueTypingRow.

Module R <: Loquat.LibCubical.GlueTypingRow.GlueJudgments.
  Include Loquat.CartesianTarget.RowTyping.R.
  Definition ty_subst1 := Loquat.CartesianTarget.Syntax.ty_subst1.
  Definition TGlue := Loquat.CartesianTarget.Syntax.TGlue.
  Definition equiv := Loquat.CartesianTarget.Equivalences.equiv.
  Definition equiv_snd T B :=
    TPi (ty_ren S B) (Loquat.CartesianTarget.Equivalences.contractible
      (Loquat.CartesianTarget.Equivalences.hfiber (ty_ren S (ty_ren S T)) (ty_ren S (ty_ren S B)) (var 1) (var 0))).
  Definition equiv_fun := Loquat.CartesianTarget.Equivalences.equiv_fun.
  Definition equiv_def T B := eq_refl (equiv T B).
  Definition equiv_fun_def f := eq_refl (equiv_fun f).
  Definition cof_le_swap := Loquat.CartesianInterval_Conj.Stability.cof_le_swap.
  Definition ty_subst1_shift := Loquat.CartesianTarget.IdentitySquare.ty_subst1_shift.
  Definition W_glue := Loquat.CartesianTarget.Typing.W_glue.
  Definition T_app := Loquat.CartesianTarget.Typing.T_app.
  Definition T_fst := Loquat.CartesianTarget.Typing.T_fst.
  Definition TE_refl := Loquat.CartesianTarget.Typing.TE_refl.
  Definition TE_glue := Loquat.CartesianTarget.Typing.TE_glue.
  Definition E_app := Loquat.CartesianTarget.Typing.E_app.
  Definition wf_glue_inv := Loquat.CartesianTarget.Inversion.wf_glue_inv.
End R.
