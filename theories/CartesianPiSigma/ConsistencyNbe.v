(** Consistency of C1c from the completeness of its normalization by
    evaluation, beside the proof in Consistency.v from the model of
    closed terms. If [true] and [false] were equal at the booleans in
    the empty context, completeness (NbeCompleteness.v) would read both
    back, at some fuel each, to one normal form; but at any fuel that
    reads them back at all, they read back to themselves. The
    experiment "Consistency from Dec, on C1c" of the system map, written
    up in docs/experiments/consistency-from-dec.md.

    Source: Written here, for the experiment.

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.NbeCompleteness,
    CartesianPiSigma.Typing, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPiSigma Require Import Typing NbeCompleteness.
Import ListNotations.

(** At fuel 0 the normalization function returns [None]; at any other
    fuel it reads [true] and [false] back to themselves, so a common
    normal form is impossible. *)
Theorem consistency_nbe : ~ tm_eq [] [] ttrue tfalse TBool.
Proof.
  intros H; destruct (nbe_complete _ _ _ _ H) as (v & ([|n] & Hn) & ([|m] & Hm));
    cbn in Hn, Hm; congruence.
Qed.
