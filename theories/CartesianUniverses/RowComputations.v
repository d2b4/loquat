(** C4's row of the computations of normalization by evaluation: the
    row of `RowContexts.v`, with C1a's stages, C4's readings and their
    order, evaluation and readback, and the laws that the proofs of
    `LibCubical/ComputationsRow.v` use, the fields of its module type
    [ComputationsDomain], each bound to C4's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each definition holds by [eq_refl].

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianInterval Require Stages.
From Loquat.CartesianUniverses Require Domain Evaluation FuelOrder ReadingLaws ReadingReq Fuel RowContexts.
From Loquat.LibCubical Require ComputationsRow.

Module R <: Loquat.LibCubical.ComputationsRow.ComputationsDomain.
  Include Loquat.CartesianUniverses.RowContexts.R.
  Definition stage := Loquat.CartesianInterval.Stages.stage.
  Definition seq := Loquat.CartesianInterval.Stages.seq.
  Definition dcomp := Loquat.CartesianInterval.Stages.dcomp.
  Definition rd := Loquat.CartesianUniverses.Domain.rd.
  Definition rle := Loquat.CartesianUniverses.FuelOrder.rle.
  Definition rd_ren := Loquat.CartesianUniverses.Domain.rd_ren.
  Definition vle := Loquat.CartesianUniverses.FuelOrder.vle.
  Definition env_le := Loquat.CartesianUniverses.FuelOrder.env_le.
  Definition vshift := Loquat.CartesianUniverses.Domain.vshift.
  Definition vren := Loquat.CartesianUniverses.Domain.vren.
  Definition eval := Loquat.CartesianUniverses.Evaluation.eval.
  Definition vapp := Loquat.CartesianUniverses.Evaluation.vapp.
  Definition vfst := Loquat.CartesianUniverses.Evaluation.vfst.
  Definition vsnd := Loquat.CartesianUniverses.Evaluation.vsnd.
  Definition vpapp := Loquat.CartesianUniverses.Evaluation.vpapp.
  Definition vunglue_at := Loquat.CartesianUniverses.Evaluation.vunglue_at.
  Definition readback := Loquat.CartesianUniverses.Evaluation.readback.
  Definition vle_def v v' := eq_refl (vle v v').
  Definition env_le_def rho rho' := eq_refl (env_le rho rho').
  Definition vshift_def tau v sigma := eq_refl (vshift tau v sigma).
  Definition vren_def xi v sigma := eq_refl (vren xi v sigma).
  Definition seq_refl := Loquat.CartesianInterval.Stages.seq_refl.
  Definition rle_trans := Loquat.CartesianUniverses.ReadingReq.rle_trans.
  Definition rle_ren := Loquat.CartesianUniverses.FuelOrder.rle_ren.
  Definition vle_refl := Loquat.CartesianUniverses.FuelOrder.vle_refl.
  Definition env_le_refl := Loquat.CartesianUniverses.FuelOrder.env_le_refl.
  Definition eval_le := Loquat.CartesianUniverses.Fuel.eval_le.
  Definition vunglue_at_le := Loquat.CartesianUniverses.Fuel.vunglue_at_le.
  Definition vunglue_at_env := Loquat.CartesianUniverses.ReadingLaws.vunglue_at_env.
  Definition vapp_le := Loquat.CartesianUniverses.Fuel.vapp_le.
  Definition vpapp_le := Loquat.CartesianUniverses.Fuel.vpapp_le.
  Definition vfst_le := Loquat.CartesianUniverses.Fuel.vfst_le.
  Definition vsnd_le := Loquat.CartesianUniverses.Fuel.vsnd_le.
  Definition readback_le := Loquat.CartesianUniverses.Fuel.readback_le.
End R.
