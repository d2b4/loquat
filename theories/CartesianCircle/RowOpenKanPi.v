(** C3's row of the Kan operation at Π types for open terms: the row of
    `RowOpenKanSigma.v`, with C3's [com_pi], its computations of size,
    substitution and renaming at Π types and application, and the laws,
    rules and lemmas of C3's judgments and computability that
    `LibCubical/OpenKanPiRow.v`'s [OpenKanPiJudgments] takes, each bound
    to C3's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each computation holds by [eq_refl].

    System: CartesianCircle. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianInterval Require Semantics.
From Loquat.CartesianCircle Require ComPiSigmaSteps ComPiSigmaTyping ContextLaws
  FillTyping Induction OpenComputability OpenKanSigma OpenTypes RowOpenKanSigma Shapes
  Typing.
From Loquat.LibCubical Require OpenKanPiRow.

Module R <: Loquat.LibCubical.OpenKanPiRow.OpenKanPiJudgments.
  Include Loquat.CartesianCircle.RowOpenKanSigma.R.
  Definition com_pi := Loquat.CartesianCircle.Typing.com_pi.
  Definition csubst_cbot sigma := eq_refl (csubst sigma cbot).
  Definition ty_size_pi A B := eq_refl (ty_size (TPi A B)).
  Definition ty_dsubst_pi sigma A B := eq_refl (ty_dsubst sigma (TPi A B)).
  Definition kan_ok_target phi Gamma A r r' (r'' : dim) a t b :=
    eq_refl (kan_ok phi Gamma A r r' a t b).
  Definition consistent := Loquat.CartesianInterval.Semantics.consistent.
  Definition ty_ren_id := Loquat.CartesianCircle.ContextLaws.ty_ren_id.
  Definition tm_ren_id := Loquat.CartesianCircle.ContextLaws.tm_ren_id.
  Definition ty_size_ren := Loquat.CartesianCircle.Shapes.ty_size_ren.
  Definition tm_dsubst_com_pi := Loquat.CartesianCircle.Induction.tm_dsubst_com_pi.
  Definition tm_ren_com_pi := Loquat.CartesianCircle.Induction.tm_ren_com_pi.
  Definition E_com_pi := Loquat.CartesianCircle.Typing.E_com_pi.
  Definition has_ty_com_pi := Loquat.CartesianCircle.ComPiSigmaTyping.has_ty_com_pi.
  Definition com_pi_app := Loquat.CartesianCircle.ComPiSigmaSteps.com_pi_app.
  Definition kan_ok_coe := Loquat.CartesianCircle.FillTyping.kan_ok_coe nil.
  Definition kan_ok_pi_app := Loquat.CartesianCircle.ComPiSigmaSteps.kan_ok_pi_app.
  Definition kan_ok_ren := Loquat.CartesianCircle.ComPiSigmaSteps.kan_ok_ren.
  Definition ren_ok_id := Loquat.CartesianCircle.ContextLaws.ren_ok_id.
  Definition ren_ok_dsubst := Loquat.CartesianCircle.ContextLaws.ren_ok_dsubst.
  Definition ren_ok_dshift := Loquat.CartesianCircle.ContextLaws.ren_ok_dshift.
  Definition ocompty_pi := Loquat.CartesianCircle.OpenTypes.ocompty_pi.
  Definition ocomp_pi := Loquat.CartesianCircle.OpenComputability.ocomp_pi.
  Definition ocomp_app := Loquat.CartesianCircle.OpenComputability.ocomp_app.
  Definition ocomp_fill := Loquat.CartesianCircle.OpenKanSigma.ocomp_fill.
End R.
