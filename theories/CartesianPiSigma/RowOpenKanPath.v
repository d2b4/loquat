(** C1c's row of the Kan operation at path types for open terms: the
    row of `RowOpenIntro.v`, with C1c's [com_path] and its parts, its
    sizes of types, the definitions of [ocomp_on] and [kan_comp], C1a's
    laws of substitution that [KanPathSubst.v] proves, and the lemmas of
    C1c's judgments and computability that
    `LibCubical/OpenKanPathRow.v`'s [OpenKanPathJudgments] takes, each
    bound to C1c's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each definition or computation holds
    by [eq_refl].

    System: CartesianPiSigma. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianPiSigma Require ComPathTyping DimStability Induction KanTyping
  Model NormalSystems OpenKan RowOpenIntro SyntaxLaws Typing.
From Loquat.CartesianInterval Require Decision KanPathSubst.
From Loquat.LibCubical Require OpenKanPathRow.

Module R <: Loquat.LibCubical.OpenKanPathRow.OpenKanPathJudgments.
  Include Loquat.CartesianPiSigma.RowOpenIntro.R.
  Definition ty_size := Loquat.CartesianPiSigma.Model.ty_size.
  Definition ocomp_on := Loquat.CartesianPiSigma.NormalSystems.ocomp_on.
  Definition kan_comp := Loquat.CartesianPiSigma.OpenKan.kan_comp.
  Definition cshift_ctx_nil := eq_refl (cshift_ctx nil).
  Definition csubst_cshift_com_path_cof theta a :=
    eq_refl (csubst theta (cshift (com_path_cof a))).
  Definition ty_size_path B a0 a1 := eq_refl (ty_size (TPath B a0 a1)).
  Definition tm_dsubst_com_path_tube theta a0 a1 a t :=
    eq_refl (tm_dsubst theta (com_path_tube a0 a1 a t)).
  Definition com_path_base_dsubst1 s b :=
    eq_refl (tm_dsubst (dscons s dvar) (com_path_base b)).
  Definition ocomp_on_def a Gamma A t := eq_refl (ocomp_on a Gamma A t).
  Definition kan_comp_def A := eq_refl (kan_comp A).
  Definition entails_nil_or := Loquat.CartesianInterval.Decision.entails_nil_or.
  Definition entails_nil_eq := Loquat.CartesianInterval.Decision.entails_nil_eq.
  Definition dswap_ins1 := Loquat.CartesianInterval.KanPathSubst.dswap_ins1.
  Definition dup_ins1_dswap := Loquat.CartesianInterval.KanPathSubst.dup_ins1_dswap.
  Definition dscons_ins1_dswap := Loquat.CartesianInterval.KanPathSubst.dscons_ins1_dswap.
  Definition cshift_ins1 := Loquat.CartesianInterval.KanPathSubst.cshift_ins1.
  Definition dup_dup_dscons := Loquat.CartesianInterval.KanPathSubst.dup_dup_dscons.
  Definition dup_dup_dswap := Loquat.CartesianInterval.KanPathSubst.dup_dup_dswap.
  Definition dscons_shift_dup_dswap :=
    Loquat.CartesianInterval.KanPathSubst.dscons_shift_dup_dswap.
  Definition ctx_dsubst_ins1 := Loquat.CartesianPiSigma.KanTyping.ctx_dsubst_ins1.
  Definition tm_dsubst1_shift := Loquat.CartesianPiSigma.SyntaxLaws.tm_dsubst1_shift.
  Definition ty_size_dsubst := Loquat.CartesianPiSigma.Model.ty_size_dsubst.
  Definition tm_dsubst_com_path := Loquat.CartesianPiSigma.Induction.tm_dsubst_com_path.
  Definition E_com_path := Loquat.CartesianPiSigma.Typing.E_com_path.
  Definition has_ty_com_path := Loquat.CartesianPiSigma.ComPathTyping.has_ty_com_path.
  Definition kan_ok_path_body := Loquat.CartesianPiSigma.ComPathTyping.kan_ok_path_body.
  Definition has_ty_dsubst_cof :=
    proj1 (proj2 (proj2 Loquat.CartesianPiSigma.DimStability.judg_dsubst)).
  Definition tm_eq_dsubst_cof :=
    proj2 (proj2 (proj2 (proj2 Loquat.CartesianPiSigma.DimStability.judg_dsubst))).
  Definition ocomp_on_dsubst := Loquat.CartesianPiSigma.NormalSystems.ocomp_on_dsubst.
End R.
