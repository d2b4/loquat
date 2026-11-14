(** C1c's row of the typing of the Kan equation of path types: the row
    of `RowComPiSigmaTyping.v`, with the definitions of [com_path] and
    its parts, their computations, and the laws, rules and lemmas that
    `LibCubical/ComPathTypingRow.v`'s [ComPathJudgments] takes, each
    bound to C1c's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each definition or computation holds
    by [eq_refl].

    System: CartesianPiSigma. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianPiSigma Require DimStability KanSystems KanTyping
  RowComPiSigmaTyping Syntax Typing.
From Loquat.CartesianInterval Require Syntax SyntaxLaws Unifiers.
From Loquat.LibCubical Require ComPathTypingRow.

Module R <: Loquat.LibCubical.ComPathTypingRow.ComPathJudgments.
  Include Loquat.CartesianPiSigma.RowComPiSigmaTyping.R.
  Definition csubst1 := Loquat.CartesianInterval.Syntax.csubst1.
  Definition plam := Loquat.CartesianPiSigma.Syntax.plam.
  Definition com_path := Loquat.CartesianPiSigma.Typing.com_path.
  Definition com_path_cof := Loquat.CartesianPiSigma.KanTyping.com_path_cof.
  Definition com_path_tube := Loquat.CartesianPiSigma.KanTyping.com_path_tube.
  Definition com_path_base := Loquat.CartesianPiSigma.KanTyping.com_path_base.
  Definition csubst1_def r a := eq_refl (csubst1 r a).
  Definition csubst_ceq sigma r s := eq_refl (csubst sigma (ceq r s)).
  Definition csubst_cor sigma a b := eq_refl (csubst sigma (cor a b)).
  Definition cof_le_intro : forall psi phi,
    (forall c, List.In c phi -> entails psi c) -> cof_le psi phi := fun _ _ H => H.
  Definition dsubst_shift_dim := Loquat.CartesianInterval.SyntaxLaws.dsubst_shift_dim.
  Definition csubst1_shift := Loquat.CartesianInterval.SyntaxLaws.csubst1_shift.
  Definition unifier_pin0 := Loquat.CartesianInterval.Unifiers.unifier_pin0.
  Definition dswap_dscons_shift := Loquat.CartesianInterval.SyntaxLaws.dswap_dscons_shift.
  Definition dins1_dscons_shift := Loquat.CartesianInterval.SyntaxLaws.dins1_dscons_shift.
  Definition dup_dshift_dscons := Loquat.CartesianInterval.SyntaxLaws.dup_dshift_dscons.
  Definition dshift_dscons := Loquat.CartesianInterval.SyntaxLaws.dshift_dscons.
  Definition dup_dscons_swap := Loquat.CartesianInterval.SyntaxLaws.dup_dscons_swap.
  Definition dup_dscons2 := Loquat.CartesianInterval.SyntaxLaws.dup_dscons2.
  Definition dins1_dscons2 := Loquat.CartesianInterval.SyntaxLaws.dins1_dscons2.
  Definition tm_dsubst_com sigma A r r' a t b :=
    eq_refl (tm_dsubst sigma (com A r r' a t b)).
  Definition com_path_cof_def a := eq_refl (com_path_cof a).
  Definition csubst1_com_path_cof r a := eq_refl (csubst (dscons r dvar) (com_path_cof a)).
  Definition com_path_tube_dsubst1 s a0 a1 a t := eq_refl (tm_dsubst1 s (com_path_tube a0 a1 a t)).
  Definition com_path_base_def b := eq_refl (com_path_base b).
  Definition T_plam_wf phi Gamma A t a0 a1 (_ : wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A) :=
    Loquat.CartesianPiSigma.Typing.T_plam phi Gamma A t a0 a1.
  Definition has_ty_dshift := Loquat.CartesianPiSigma.DimStability.has_ty_dshift.
  Definition split3_eq := Loquat.CartesianPiSigma.KanSystems.split3_eq.
  Definition ctx_dsubst_shift2 := Loquat.CartesianPiSigma.KanTyping.ctx_dsubst_shift2.
  Definition com_path_parts := Loquat.CartesianPiSigma.KanTyping.com_path_parts.
  Definition com_path_tube_typed := Loquat.CartesianPiSigma.KanTyping.com_path_tube_typed.
End R.
