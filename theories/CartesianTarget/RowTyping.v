(** C5's row of typing: the row of `RowLaws.v` (since 2026-11-13; of
    `RowContexts.v` before), with C1a-Conj's entailment and order, C5's
    judgments, and the rules and laws that `LibCubical/KanSystems.v`
    takes, the fields of `LibCubical/KanSystemsRow.v`'s [KanJudgments],
    each bound to C5's own. With them, C5's well-formed contexts and its
    rule of variables, which `RowEquivTyping.v` takes, and through it
    `RowCtxConv.v`.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full.

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianInterval_Conj Require Entailment Stability Syntax.
From Loquat.CartesianTarget Require CofStability RowLaws Syntax Typing.
From Loquat.LibCubical Require KanSystemsRow.

Module R <: Loquat.LibCubical.KanSystemsRow.KanJudgments.
  Include Loquat.CartesianTarget.RowLaws.R.
  Definition cbot := Loquat.CartesianInterval_Conj.Syntax.cbot.
  Definition entails := Loquat.CartesianInterval_Conj.Entailment.entails.
  Definition cof_le := Loquat.CartesianInterval_Conj.Stability.cof_le.
  Definition abort := Loquat.CartesianTarget.Syntax.abort.
  Definition wf_ty := Loquat.CartesianTarget.Typing.wf_ty.
  Definition has_ty := Loquat.CartesianTarget.Typing.has_ty.
  Definition ty_eq := Loquat.CartesianTarget.Typing.ty_eq.
  Definition tm_eq := Loquat.CartesianTarget.Typing.tm_eq.
  Definition E_hyp := Loquat.CartesianInterval_Conj.Entailment.E_hyp.
  Definition entails_refl := Loquat.CartesianInterval_Conj.Entailment.E_refl.
  Definition E_or_l := Loquat.CartesianInterval_Conj.Entailment.E_or_l.
  Definition E_or_r := Loquat.CartesianInterval_Conj.Entailment.E_or_r.
  Definition entails_bot01 := Loquat.CartesianInterval_Conj.Entailment.entails_bot01.
  Definition entails_weaken := Loquat.CartesianInterval_Conj.Stability.entails_weaken.
  Definition cof_le_incl := Loquat.CartesianInterval_Conj.Stability.cof_le_incl.
  Definition wf_ty_cof_le := proj1 (proj2 Loquat.CartesianTarget.CofStability.judg_cof_le).
  Definition has_ty_cof_le := proj1 (proj2 (proj2 Loquat.CartesianTarget.CofStability.judg_cof_le)).
  Definition tm_eq_cof_le phi psi Gamma t u A (H : tm_eq phi Gamma t u A)
    (Hle : cof_le psi phi) : tm_eq psi Gamma t u A :=
    proj2 (proj2 (proj2 (proj2 Loquat.CartesianTarget.CofStability.judg_cof_le))) _ _ _ _ _ H _ Hle.
  Definition has_ty_cof_cut := Loquat.CartesianTarget.CofStability.has_ty_cof_cut.
  Definition tm_eq_or := Loquat.CartesianTarget.CofStability.tm_eq_or.
  Definition T_conv := Loquat.CartesianTarget.Typing.T_conv.
  Definition T_papp := Loquat.CartesianTarget.Typing.T_papp.
  Definition T_split := Loquat.CartesianTarget.Typing.T_split.
  Definition E_refl := Loquat.CartesianTarget.Typing.E_refl.
  Definition E_sym := Loquat.CartesianTarget.Typing.E_sym.
  Definition E_trans := Loquat.CartesianTarget.Typing.E_trans.
  Definition E_conv := Loquat.CartesianTarget.Typing.E_conv.
  Definition E_papp := Loquat.CartesianTarget.Typing.E_papp.
  Definition E_papp0 := Loquat.CartesianTarget.Typing.E_papp0.
  Definition E_papp1 := Loquat.CartesianTarget.Typing.E_papp1.
  Definition E_absurd := Loquat.CartesianTarget.Typing.E_absurd.
  Definition E_split_l := Loquat.CartesianTarget.Typing.E_split_l.
  Definition E_split_r := Loquat.CartesianTarget.Typing.E_split_r.
  Definition wf_ctx := Loquat.CartesianTarget.Typing.wf_ctx.
  Definition T_var := Loquat.CartesianTarget.Typing.T_var.
End R.
