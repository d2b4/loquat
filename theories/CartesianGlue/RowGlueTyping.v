(** C2's row of the typing of Glue: the row of `RowEquivTyping.v`, with
    C2's Glue types, the second component of an equivalence, and the
    rules and laws that `LibCubical/GlueTypingRow.v`'s [GlueJudgments]
    takes, each bound to C2's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each definition holds by [eq_refl].

    System: CartesianGlue. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianInterval Require Stability.
From Loquat.CartesianGlue Require Equivalences Injectivity RowEquivTyping SubstLaws Typing.
From Loquat.LibCubical Require GlueTypingRow.

Module R <: Loquat.LibCubical.GlueTypingRow.GlueJudgments.
  Include Loquat.CartesianGlue.RowEquivTyping.R.
  Definition TGlue := Loquat.CartesianGlue.Syntax.TGlue.
  Definition equiv_snd T B :=
    TPi (ty_ren S B) (Loquat.CartesianGlue.Equivalences.contractible
      (Loquat.CartesianGlue.Equivalences.hfiber (ty_ren S (ty_ren S T)) (ty_ren S (ty_ren S B)) (var 1) (var 0))).
  Definition equiv_fun := Loquat.CartesianGlue.Equivalences.equiv_fun.
  Definition equiv_fun_def f := eq_refl (equiv_fun f).
  Definition cof_le_swap := Loquat.CartesianInterval.Stability.cof_le_swap.
  Definition ty_subst1_shift := Loquat.CartesianGlue.SubstLaws.ty_subst1_shift.
  Definition W_glue := Loquat.CartesianGlue.Typing.W_glue.
  Definition T_fst := Loquat.CartesianGlue.Typing.T_fst.
  Definition TE_refl := Loquat.CartesianGlue.Typing.TE_refl.
  Definition TE_glue := Loquat.CartesianGlue.Typing.TE_glue.
  Definition E_app := Loquat.CartesianGlue.Typing.E_app.
  Definition wf_glue_inv := Loquat.CartesianGlue.Injectivity.wf_glue_inv.
End R.
