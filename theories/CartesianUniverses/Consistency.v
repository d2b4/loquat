(** Consistency of C4 from the completeness of its normalization by
    evaluation, by the route of C3's Consistency.v. If [true] and
    [false] were equal at the booleans in the empty context,
    completeness (NbeCompleteness.v) would read both back, at some fuel
    each, to one normal form; but at any fuel that reads them back at
    all, they read back to themselves. This gives consistency, not
    canonicity: a composition at the booleans whose cofibration does
    not hold is neutral (NfOf.v), even in the empty context, whose terms
    may name dimensions.

    Source: Written here, following C3's Consistency.v (CartesianCircle),
    which follows C2's (CartesianGlue) and C1c's ConsistencyNbe.v
    (CartesianPiSigma), the experiment "Consistency from Dec, on C1c"
    (docs/experiments/consistency-from-dec.md).

    System: CartesianUniverses. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Import Typing NbeCompleteness.
Import ListNotations.

(** At fuel 0 the normalization function returns [None]; at any other
    fuel it reads [true] and [false] back to themselves, so a common
    normal form is impossible. *)
Theorem consistency : ~ tm_eq [] [] ttrue tfalse TBool.
Proof.
  intros H; destruct (nbe_complete _ _ _ _ H) as (v & ([|n] & Hn) & ([|m] & Hm));
    cbn in Hn, Hm; congruence.
Qed.
