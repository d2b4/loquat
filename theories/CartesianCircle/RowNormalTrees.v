(** C3's row of normal trees: the row of `RowPrimes.v`, with C1a's
    order unfolded, its reflexivity and the equivalence of a cofibration
    with its normal form, and C3's shapes, normal forms, normalization
    at an instance and rules of systems, which
    `LibCubical/NormalTreesRow.v`'s [NormalTreesJudgments] takes, each
    bound to C3's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each law holds by [eq_refl].

    System: CartesianCircle. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.CartesianInterval Require NormalEquiv Stability.
From Loquat.CartesianCircle Require NormalForms Normalization RowPrimes Shapes Typing.
From Loquat.LibCubical Require NormalTreesRow.

Module R <: Loquat.LibCubical.NormalTreesRow.NormalTreesJudgments.
  Include Loquat.CartesianCircle.RowPrimes.R.
  Definition cof_le_def psi phi := eq_refl (cof_le psi phi).
  Definition cof_le_refl := Loquat.CartesianInterval.Stability.cof_le_refl.
  Definition nf_equiv := Loquat.CartesianInterval.NormalEquiv.nf_equiv.
  Definition shape := Loquat.CartesianCircle.Shapes.shape.
  Definition SBool := Loquat.CartesianCircle.Shapes.SBool.
  Definition shape_dsubst := Loquat.CartesianCircle.Shapes.shape_dsubst.
  Definition shape_of := Loquat.CartesianCircle.Shapes.shape_of.
  Definition shape_of_TBool := eq_refl (shape_of TBool).
  Definition nf_tm := Loquat.CartesianCircle.NormalForms.nf_tm.
  Definition nfty := Loquat.CartesianCircle.NormalForms.nfty.
  Definition normalization_inst := Loquat.CartesianCircle.Normalization.normalization_inst.
  Definition normalization_ty := Loquat.CartesianCircle.Normalization.normalization_ty.
  Definition E_split_eta := Loquat.CartesianCircle.Typing.E_split_eta.
  Definition E_split := Loquat.CartesianCircle.Typing.E_split.
End R.
