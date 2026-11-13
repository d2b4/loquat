(** C3's row of path inversion: the row of `RowKanTyping.v`, with the
    satisfaction of cofibrations by a stage, the equality of path data,
    the inversion of equal path types without hypotheses, the
    restriction of the judgments to the stages that satisfy their
    cofibrations, and the substitution of one dimension in the
    judgments, that `LibCubical/PathInversionRow.v`'s
    [PathInversionJudgments] takes, each bound to C3's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each definition holds by [eq_refl].

    System: CartesianCircle. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianCircle Require ContextLaws DimStability Injectivity Restriction
  RowKanTyping.
From Loquat.LibCubical Require PathInversionRow.

Module R <: Loquat.LibCubical.PathInversionRow.PathInversionJudgments.
  Include Loquat.CartesianCircle.RowKanTyping.R.
  Definition sat := Loquat.CartesianInterval.Instances.sat.
  Definition path_eq := Loquat.CartesianCircle.Injectivity.path_eq.
  Definition sat_def theta phi := eq_refl (sat theta phi).
  Definition path_eq_def psi Gamma A a0 a1 B b0 b1 :=
    eq_refl (path_eq psi Gamma A a0 a1 B b0 b1).
  Definition dctx_comp := Loquat.CartesianCircle.ContextLaws.dctx_comp.
  Definition dctx_dshift := Loquat.CartesianCircle.ContextLaws.dctx_dshift.
  Definition path_eq_inv := Loquat.CartesianCircle.Injectivity.path_eq_inv.
  Definition wf_ty_dsubst1 := Loquat.CartesianCircle.DimStability.wf_ty_dsubst1.
  Definition ty_eq_dsubst1 := Loquat.CartesianCircle.DimStability.ty_eq_dsubst1.
  Definition ty_eq_inst := Loquat.CartesianCircle.Restriction.ty_eq_inst.
  Definition ty_eq_of_instances := Loquat.CartesianCircle.Restriction.ty_eq_of_instances.
  Definition tm_eq_of_instances := Loquat.CartesianCircle.Restriction.tm_eq_of_instances.
End R.
