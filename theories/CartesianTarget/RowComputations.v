(** C5's row of the computations of normalization by evaluation: the
    row of `RowContexts.v`, with C1a's stages, C5's readings and their
    order, evaluation and readback, and the laws that the proofs of
    `LibCubical/ComputationsRow.v` use, the fields of its module type
    [ComputationsDomain], each bound to C5's own.

    Source: Written here, as the reuse pilot's rows
    (`docs/experiments/cubical-reuse.md`, "Variant (b)"); each alias
    names its target in full, and each definition holds by [eq_refl].

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianInterval Require Stages.
From Loquat.CartesianTarget Require Domain Evaluation FuelOrder ReadingLaws ReadingReq FuelLaws RowContexts.
From Loquat.LibCubical Require ComputationsRow.

Module R <: Loquat.LibCubical.ComputationsRow.ComputationsDomain.
  Include Loquat.CartesianTarget.RowContexts.R.
  Definition stage := Loquat.CartesianInterval.Stages.stage.
  Definition seq := Loquat.CartesianInterval.Stages.seq.
  Definition dcomp := Loquat.CartesianInterval.Stages.dcomp.
  Definition rd := Loquat.CartesianTarget.Domain.rd.
  Definition rle := Loquat.CartesianTarget.FuelOrder.rle.
  Definition rd_ren := Loquat.CartesianTarget.Domain.rd_ren.
  Definition vle := Loquat.CartesianTarget.FuelOrder.vle.
  Definition env_le := Loquat.CartesianTarget.FuelOrder.env_le.
  Definition vshift := Loquat.CartesianTarget.Domain.vshift.
  Definition vren := Loquat.CartesianTarget.Domain.vren.
  Definition eval := Loquat.CartesianTarget.Evaluation.eval.
  Definition vapp := Loquat.CartesianTarget.Evaluation.vapp.
  Definition vfst := Loquat.CartesianTarget.Evaluation.vfst.
  Definition vsnd := Loquat.CartesianTarget.Evaluation.vsnd.
  Definition vpapp := Loquat.CartesianTarget.Evaluation.vpapp.
  Definition vunglue_at := Loquat.CartesianTarget.Evaluation.vunglue_at.
  Definition readback := Loquat.CartesianTarget.Evaluation.readback.
  Definition vle_def v v' := eq_refl (vle v v').
  Definition env_le_def rho rho' := eq_refl (env_le rho rho').
  Definition vshift_def tau v sigma := eq_refl (vshift tau v sigma).
  Definition vren_def xi v sigma := eq_refl (vren xi v sigma).
  Definition seq_refl := Loquat.CartesianInterval.Stages.seq_refl.
  Definition rle_trans := Loquat.CartesianTarget.ReadingReq.rle_trans.
  Definition rle_ren := Loquat.CartesianTarget.FuelOrder.rle_ren.
  Definition vle_refl := Loquat.CartesianTarget.FuelOrder.vle_refl.
  Definition env_le_refl := Loquat.CartesianTarget.FuelOrder.env_le_refl.
  Definition eval_le := Loquat.CartesianTarget.FuelLaws.eval_le.
  Definition vunglue_at_le := Loquat.CartesianTarget.FuelLaws.vunglue_at_le.
  Definition vunglue_at_env := Loquat.CartesianTarget.ReadingLaws.vunglue_at_env.
  Definition vapp_le := Loquat.CartesianTarget.FuelLaws.vapp_le.
  Definition vpapp_le := Loquat.CartesianTarget.FuelLaws.vpapp_le.
  Definition vfst_le := Loquat.CartesianTarget.FuelLaws.vfst_le.
  Definition vsnd_le := Loquat.CartesianTarget.FuelLaws.vsnd_le.
  Definition readback_le := Loquat.CartesianTarget.FuelLaws.readback_le.
End R.
