(** C1c's row of typing: the row of `RowContexts.v`, with C1a's
    entailment and order, the syntax of systems and paths, C1c's
    judgments, and the rules and laws that `LibCubical/KanSystems.v`
    takes, the fields of `LibCubical/KanSystemsRow.v`'s [KanJudgments],
    each bound to C1c's own. With them, C1c's well-formed contexts and
    its rule of variables, which `RowCtxConv.v` takes.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full.

    System: CartesianPiSigma. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianInterval Require Entailment Stability Syntax.
From Loquat.CartesianPiSigma Require CofStability Injectivity RowContexts Typing.
From Loquat.LibCubical Require KanSystemsRow.

Module R <: Loquat.LibCubical.KanSystemsRow.KanJudgments.
  Include Loquat.CartesianPiSigma.RowContexts.R.
  Definition cof := Loquat.CartesianInterval.Syntax.cof.
  Definition d0 := Loquat.CartesianInterval.Syntax.d0.
  Definition d1 := Loquat.CartesianInterval.Syntax.d1.
  Definition ceq := Loquat.CartesianInterval.Syntax.ceq.
  Definition cor := Loquat.CartesianInterval.Syntax.cor.
  Definition TPath := Loquat.CartesianPiSigma.Syntax.TPath.
  Definition papp := Loquat.CartesianPiSigma.Syntax.papp.
  Definition tsplit := Loquat.CartesianPiSigma.Syntax.tsplit.
  Definition cbot := Loquat.CartesianInterval.Syntax.cbot.
  Definition entails := Loquat.CartesianInterval.Entailment.entails.
  Definition cof_le := Loquat.CartesianInterval.Stability.cof_le.
  Definition abort := Loquat.CartesianPiSigma.Syntax.abort.
  Definition wf_ty := Loquat.CartesianPiSigma.Typing.wf_ty.
  Definition has_ty := Loquat.CartesianPiSigma.Typing.has_ty.
  Definition ty_eq := Loquat.CartesianPiSigma.Typing.ty_eq.
  Definition tm_eq := Loquat.CartesianPiSigma.Typing.tm_eq.
  Definition E_hyp := Loquat.CartesianInterval.Entailment.E_hyp.
  Definition entails_refl := Loquat.CartesianInterval.Entailment.E_refl.
  Definition E_or_l := Loquat.CartesianInterval.Entailment.E_or_l.
  Definition E_or_r := Loquat.CartesianInterval.Entailment.E_or_r.
  Definition entails_bot01 := Loquat.CartesianInterval.Entailment.entails_bot01.
  Definition entails_weaken := Loquat.CartesianInterval.Stability.entails_weaken.
  Definition cof_le_incl := Loquat.CartesianInterval.Stability.cof_le_incl.
  Definition wf_ty_cof_le := proj1 (proj2 Loquat.CartesianPiSigma.CofStability.judg_cof_le).
  Definition has_ty_cof_le := proj1 (proj2 (proj2 Loquat.CartesianPiSigma.CofStability.judg_cof_le)).
  Definition tm_eq_cof_le phi psi Gamma t u A (H : tm_eq phi Gamma t u A)
    (Hle : cof_le psi phi) : tm_eq psi Gamma t u A :=
    proj2 (proj2 (proj2 (proj2 Loquat.CartesianPiSigma.CofStability.judg_cof_le))) _ _ _ _ _ H _ Hle.
  Definition has_ty_cof_cut := Loquat.CartesianPiSigma.CofStability.has_ty_cof_cut.
  Definition tm_eq_or := Loquat.CartesianPiSigma.Injectivity.tm_eq_or.
  Definition T_conv := Loquat.CartesianPiSigma.Typing.T_conv.
  Definition T_papp := Loquat.CartesianPiSigma.Typing.T_papp.
  Definition T_split := Loquat.CartesianPiSigma.Typing.T_split.
  Definition E_refl := Loquat.CartesianPiSigma.Typing.E_refl.
  Definition E_sym := Loquat.CartesianPiSigma.Typing.E_sym.
  Definition E_trans := Loquat.CartesianPiSigma.Typing.E_trans.
  Definition E_conv := Loquat.CartesianPiSigma.Typing.E_conv.
  Definition E_papp := Loquat.CartesianPiSigma.Typing.E_papp.
  Definition E_papp0 := Loquat.CartesianPiSigma.Typing.E_papp0.
  Definition E_papp1 := Loquat.CartesianPiSigma.Typing.E_papp1.
  Definition E_absurd := Loquat.CartesianPiSigma.Typing.E_absurd.
  Definition E_split_l := Loquat.CartesianPiSigma.Typing.E_split_l.
  Definition E_split_r := Loquat.CartesianPiSigma.Typing.E_split_r.
  Definition wf_ctx := Loquat.CartesianPiSigma.Typing.wf_ctx.
  Definition T_var := Loquat.CartesianPiSigma.Typing.T_var.
End R.
