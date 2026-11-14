(** C4's row of typing: the row of `RowLaws.v` (since 2026-11-13; of
    `RowContexts.v` before), with C1a's entailment and order, C4's
    judgments, and the rules and laws that `LibCubical/KanSystems.v`
    takes, the fields of `LibCubical/KanSystemsRow.v`'s [KanJudgments],
    each bound to C4's own. With them, C4's well-formed contexts and its
    rule of variables, which `RowEquivTyping.v` takes, and through it
    `RowCtxConv.v`; and its booleans, which `RowConsistency.v` and
    `RowSysFaces.v` take.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full.

    System: CartesianUniverses. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianInterval Require Entailment Stability Syntax.
From Loquat.CartesianUniverses Require CofStability RowLaws Syntax Typing.
From Loquat.LibCubical Require KanSystemsRow.

Module R <: Loquat.LibCubical.KanSystemsRow.KanJudgments.
  Include Loquat.CartesianUniverses.RowLaws.R.
  Definition cbot := Loquat.CartesianInterval.Syntax.cbot.
  Definition entails := Loquat.CartesianInterval.Entailment.entails.
  Definition cof_le := Loquat.CartesianInterval.Stability.cof_le.
  Definition abort := Loquat.CartesianUniverses.Syntax.abort.
  Definition TBool := Loquat.CartesianUniverses.Syntax.TBool.
  Definition ttrue := Loquat.CartesianUniverses.Syntax.ttrue.
  Definition tfalse := Loquat.CartesianUniverses.Syntax.tfalse.
  Definition wf_ty := Loquat.CartesianUniverses.Typing.wf_ty.
  Definition has_ty := Loquat.CartesianUniverses.Typing.has_ty.
  Definition ty_eq := Loquat.CartesianUniverses.Typing.ty_eq.
  Definition tm_eq := Loquat.CartesianUniverses.Typing.tm_eq.
  Definition E_hyp := Loquat.CartesianInterval.Entailment.E_hyp.
  Definition entails_refl := Loquat.CartesianInterval.Entailment.E_refl.
  Definition E_or_l := Loquat.CartesianInterval.Entailment.E_or_l.
  Definition E_or_r := Loquat.CartesianInterval.Entailment.E_or_r.
  Definition entails_bot01 := Loquat.CartesianInterval.Entailment.entails_bot01.
  Definition entails_weaken := Loquat.CartesianInterval.Stability.entails_weaken.
  Definition cof_le_incl := Loquat.CartesianInterval.Stability.cof_le_incl.
  Definition wf_ty_cof_le := proj1 (proj2 Loquat.CartesianUniverses.CofStability.judg_cof_le).
  Definition has_ty_cof_le := proj1 (proj2 (proj2 Loquat.CartesianUniverses.CofStability.judg_cof_le)).
  Definition tm_eq_cof_le phi psi Gamma t u A (H : tm_eq phi Gamma t u A)
    (Hle : cof_le psi phi) : tm_eq psi Gamma t u A :=
    proj2 (proj2 (proj2 (proj2 Loquat.CartesianUniverses.CofStability.judg_cof_le))) _ _ _ _ _ H _ Hle.
  Definition has_ty_cof_cut := Loquat.CartesianUniverses.CofStability.has_ty_cof_cut.
  Definition tm_eq_or := Loquat.CartesianUniverses.CofStability.tm_eq_or.
  Definition T_conv := Loquat.CartesianUniverses.Typing.T_conv.
  Definition T_papp := Loquat.CartesianUniverses.Typing.T_papp.
  Definition T_split := Loquat.CartesianUniverses.Typing.T_split.
  Definition E_refl := Loquat.CartesianUniverses.Typing.E_refl.
  Definition E_sym := Loquat.CartesianUniverses.Typing.E_sym.
  Definition E_trans := Loquat.CartesianUniverses.Typing.E_trans.
  Definition E_conv := Loquat.CartesianUniverses.Typing.E_conv.
  Definition E_papp := Loquat.CartesianUniverses.Typing.E_papp.
  Definition E_papp0 := Loquat.CartesianUniverses.Typing.E_papp0.
  Definition E_papp1 := Loquat.CartesianUniverses.Typing.E_papp1.
  Definition E_absurd := Loquat.CartesianUniverses.Typing.E_absurd.
  Definition E_split_l := Loquat.CartesianUniverses.Typing.E_split_l.
  Definition E_split_r := Loquat.CartesianUniverses.Typing.E_split_r.
  Definition wf_ctx := Loquat.CartesianUniverses.Typing.wf_ctx.
  Definition T_var := Loquat.CartesianUniverses.Typing.T_var.
End R.
