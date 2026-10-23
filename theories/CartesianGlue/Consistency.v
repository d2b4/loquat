(** Consistency of C2 from the completeness of its normalization by
    evaluation, by the route of C1c's ConsistencyNbe.v. If [true] and
    [false] were equal at the booleans in the empty context,
    completeness (NbeCompleteness.v) would read both back, at some fuel
    each, to one normal form; but at any fuel that reads them back at
    all, they read back to themselves. The placeholders of the readback
    stand only for the parts of a Glue type under its cofibration, so
    they do not touch these two constants. This gives consistency, not
    canonicity (system map, C2's row; backlog, 2026-10-22).

    Source: Written here, following C1c's ConsistencyNbe.v
    (CartesianPiSigma), the experiment "Consistency from Dec, on C1c"
    (docs/experiments/consistency-from-dec.md).

    System: CartesianGlue. Layer: semantic metatheory.
    Dependencies: CartesianGlue.NbeCompleteness, CartesianGlue.Typing,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianGlue Require Import Typing NbeCompleteness.
Import ListNotations.

(** At fuel 0 the normalization function returns [None]; at any other
    fuel it reads [true] and [false] back to themselves, so a common
    normal form is impossible. *)
Theorem consistency : ~ tm_eq [] [] ttrue tfalse TBool.
Proof.
  intros H; destruct (nbe_complete _ _ _ _ H) as (v & ([|n] & Hn) & ([|m] & Hm));
    cbn in Hn, Hm; congruence.
Qed.
