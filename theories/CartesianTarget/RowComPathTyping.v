(** C5's row of the typing of the Kan equation of path types: the row
    of `RowComPiSigmaTyping.v`, with the definitions of [com_path] and
    its parts, their computations, and the laws, rules and lemmas that
    `LibCubical/ComPathTypingRow.v`'s [ComPathJudgments] takes, each
    bound to C5's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each definition or computation holds
    by [eq_refl].

    System: CartesianTarget. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianTarget Require KanEquations KanSystems KanTyping
  RowComPiSigmaTyping.
From Loquat.CartesianInterval Require SyntaxLaws.
From Loquat.CartesianInterval_Conj Require Unifiers.
From Loquat.LibCubical Require ComPathTypingRow.

Module R <: Loquat.LibCubical.ComPathTypingRow.ComPathJudgments.
  Include Loquat.CartesianTarget.RowComPiSigmaTyping.R.
  Definition com_path := Loquat.CartesianTarget.KanEquations.com_path.
  Definition com_path_cof := Loquat.CartesianTarget.KanTyping.com_path_cof.
  Definition com_path_tube := Loquat.CartesianTarget.KanTyping.com_path_tube.
  Definition com_path_base := Loquat.CartesianTarget.KanTyping.com_path_base.
  Definition cof_le_intro : forall psi phi,
    (forall c, List.In c phi -> entails psi c) -> cof_le psi phi := fun _ _ H => H.
  Definition dsubst_shift_dim := Loquat.CartesianInterval.SyntaxLaws.dsubst_shift_dim.
  Definition unifier_pin0 := Loquat.CartesianInterval_Conj.Unifiers.unifier_pin0.
  Definition dswap_dscons_shift := Loquat.CartesianInterval.SyntaxLaws.dswap_dscons_shift.
  Definition dins1_dscons_shift := Loquat.CartesianInterval.SyntaxLaws.dins1_dscons_shift.
  Definition dup_dshift_dscons := Loquat.CartesianInterval.SyntaxLaws.dup_dshift_dscons.
  Definition dshift_dscons := Loquat.CartesianInterval.SyntaxLaws.dshift_dscons.
  Definition dup_dscons_swap := Loquat.CartesianInterval.SyntaxLaws.dup_dscons_swap.
  Definition dup_dscons2 := Loquat.CartesianInterval.SyntaxLaws.dup_dscons2.
  Definition dins1_dscons2 := Loquat.CartesianInterval.SyntaxLaws.dins1_dscons2.
  Definition com_path_cof_def a := eq_refl (com_path_cof a).
  Definition csubst1_com_path_cof r a := eq_refl (csubst (dscons r dvar) (com_path_cof a)).
  Definition com_path_tube_dsubst1 s a0 a1 a t := eq_refl (tm_dsubst1 s (com_path_tube a0 a1 a t)).
  Definition com_path_base_def b := eq_refl (com_path_base b).
  Definition split3_eq := Loquat.CartesianTarget.KanSystems.split3_eq.
  Definition ctx_dsubst_shift2 := Loquat.CartesianTarget.KanTyping.ctx_dsubst_shift2.
  Definition com_path_parts := Loquat.CartesianTarget.KanTyping.com_path_parts.
  Definition com_path_tube_typed := Loquat.CartesianTarget.KanTyping.com_path_tube_typed.
End R.
