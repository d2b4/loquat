(** Consistency of C5: no term has the empty type in the empty context
    with no cofibration assumed ([consistency_empty]). Part (b) of C5's
    Cons (docs/process/decisions.md, owner decision of 2026-11-18, item
    1). A closed term of
    the empty type has a normal form, which normalization writes
    (Soundness.v's [nf_of_norm]); every term normalization writes has
    the shape [wr] (ConsistencyWrEval.v's [wr_norm]); and no normal
    form of that shape at the empty type is closed
    (ConsistencyClosed.v's [closed_empty_none]).

    Source: Written here, following the route of docs/process/
    decisions.md's entries of 2026-11-19 on C5's consistency.

    System: CartesianTarget. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import Typing Evaluation Soundness ConsistencyWrEval ConsistencyClosed.
Import ListNotations.

(** No closed term has the empty type. *)
Theorem consistency_empty t : ~ has_ty [] [] t TEmpty.
Proof.
  intros Ht; destruct (nf_of_norm _ _ _ Ht) as (v & (n & E) & N).
  exact (closed_empty_none _ _ N (wr_norm _ _ _ _ _ E)).
Qed.
