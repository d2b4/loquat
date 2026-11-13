(** Consistency of C1c from the completeness of its normalization by
    evaluation, beside the proof in Consistency.v from the model of
    closed terms. If [true] and [false] were equal at the booleans in
    the empty context, completeness (NbeCompleteness.v) would read both
    back, at some fuel each, to one normal form; but at any fuel that
    reads them back at all, they read back to themselves. The
    experiment "Consistency from Dec, on C1c" of the system map, written
    up in docs/experiments/consistency-from-dec.md.

    Source: Written here, for the experiment. Since 2026-11-13 the
    proof is LibCubical's, taken at this rung's row of consistency
    ([RowConsistency.v]) by the functor of LibCubical's
    [ConsistencyRow.v], which C2's to C4's Consistency.v include; here
    it is a named module, since Consistency.v already names its own
    theorem [consistency].

    System: CartesianPiSigma. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPiSigma Require Import Typing.
From Loquat.CartesianPiSigma Require RowConsistency.
From Loquat.LibCubical Require ConsistencyRow.
Import ListNotations.

Module Nbe := Loquat.LibCubical.ConsistencyRow.Make (Loquat.CartesianPiSigma.RowConsistency.R).

(** At fuel 0 the normalization function returns [None]; at any other
    fuel it reads [true] and [false] back to themselves, so a common
    normal form is impossible. *)
Theorem consistency_nbe : ~ tm_eq [] [] ttrue tfalse TBool.
Proof. exact Nbe.consistency. Qed.
