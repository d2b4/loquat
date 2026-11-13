(** C3's row of the Kan operation at path types for open terms: the
    row of `RowOpenIntro.v`, with C3's [com_path] and its parts, its
    sizes of types, the definitions of [ocomp_on] and [kan_comp], C1a's
    laws of substitution that [KanPathSubst.v] proves, and the lemmas of
    C3's judgments and computability that
    `LibCubical/OpenKanPathRow.v`'s [OpenKanPathJudgments] takes, each
    bound to C3's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each definition or computation holds
    by [eq_refl].

    System: CartesianCircle. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianInterval Require Decision KanPathSubst SyntaxLaws.
From Loquat.CartesianCircle Require ComPathTyping ContextLaws
  DimStability Induction KanTyping NormalSystems OpenKan RowOpenIntro
  Shapes SyntaxLaws Typing.
From Loquat.LibCubical Require OpenKanPathRow.

Module R <: Loquat.LibCubical.OpenKanPathRow.OpenKanPathJudgments.
  Include Loquat.CartesianCircle.RowOpenIntro.R.
  Definition com_path := Loquat.CartesianCircle.Typing.com_path.
  Definition ty_size := Loquat.CartesianCircle.Shapes.ty_size.
  Definition ocomp_on := Loquat.CartesianCircle.NormalSystems.ocomp_on.
  Definition kan_comp := Loquat.CartesianCircle.OpenKan.kan_comp.
  Definition com_path_cof := Loquat.CartesianCircle.KanTyping.com_path_cof.
  Definition com_path_tube := Loquat.CartesianCircle.KanTyping.com_path_tube.
  Definition com_path_base := Loquat.CartesianCircle.KanTyping.com_path_base.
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
  Definition dsubst_shift_dim := Loquat.CartesianInterval.SyntaxLaws.dsubst_shift_dim.
  Definition entails_nil_or := Loquat.CartesianInterval.Decision.entails_nil_or.
  Definition entails_nil_eq := Loquat.CartesianInterval.Decision.entails_nil_eq.
  Definition cof_le_intro : forall psi phi,
    (forall c, List.In c phi -> entails psi c) -> cof_le psi phi := fun _ _ H => H.
  Definition dswap_ins1 := Loquat.CartesianInterval.KanPathSubst.dswap_ins1.
  Definition dup_ins1_dswap := Loquat.CartesianInterval.KanPathSubst.dup_ins1_dswap.
  Definition dscons_ins1_dswap := Loquat.CartesianInterval.KanPathSubst.dscons_ins1_dswap.
  Definition cshift_ins1 := Loquat.CartesianInterval.KanPathSubst.cshift_ins1.
  Definition dup_dup_dscons := Loquat.CartesianInterval.KanPathSubst.dup_dup_dscons.
  Definition dup_dup_dswap := Loquat.CartesianInterval.KanPathSubst.dup_dup_dswap.
  Definition dscons_shift_dup_dswap :=
    Loquat.CartesianInterval.KanPathSubst.dscons_shift_dup_dswap.
  Definition dctx_dscons_dshift := Loquat.CartesianCircle.ContextLaws.dctx_dscons_dshift.
  Definition ctx_dsubst_ins1 := Loquat.CartesianCircle.KanTyping.ctx_dsubst_ins1.
  Definition tm_dsubst1_shift := Loquat.CartesianCircle.SyntaxLaws.tm_dsubst1_shift.
  Definition ty_size_dsubst := Loquat.CartesianCircle.Shapes.ty_size_dsubst.
  Definition tm_dsubst_com_path := Loquat.CartesianCircle.Induction.tm_dsubst_com_path.
  Definition com_path_parts := Loquat.CartesianCircle.KanTyping.com_path_parts.
  Definition E_com_path := Loquat.CartesianCircle.Typing.E_com_path.
  Definition has_ty_com_path := Loquat.CartesianCircle.ComPathTyping.has_ty_com_path.
  Definition kan_ok_path_body := Loquat.CartesianCircle.ComPathTyping.kan_ok_path_body.
  Definition com_path_tube_typed := Loquat.CartesianCircle.KanTyping.com_path_tube_typed.
  Definition has_ty_dsubst_cof :=
    proj1 (proj2 (proj2 Loquat.CartesianCircle.DimStability.judg_dsubst)).
  Definition tm_eq_dsubst_cof :=
    proj2 (proj2 (proj2 (proj2 Loquat.CartesianCircle.DimStability.judg_dsubst))).
  Definition ocomp_on_dsubst := Loquat.CartesianCircle.NormalSystems.ocomp_on_dsubst.
End R.
