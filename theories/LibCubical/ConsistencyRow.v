(** Consistency of a cubical rung from the completeness of its
    normalization by evaluation: [true] and [false] are not equal at
    the booleans in the empty context. If they were, completeness would
    read both back, at some fuel each, to one normal form; but at fuel
    0 the normalization function returns nothing, and at any other fuel
    it reads [true] and [false] back to themselves. A module type
    [ConsistencyJudgments] holds the row's judgmental equality, its
    booleans, its normalization function, the completeness theorem and
    the three computations the proof uses; a functor [Make] over it
    proves [consistency]. A rung's `RowConsistency.v` gives the fields,
    and its `Consistency.v` includes [Make] at that row; C1c's
    `ConsistencyNbe.v` takes it as a named module.

    Source: Written here, for the shared cubical library; the proof is
    that of C2's to C4's [Consistency.v] (CartesianGlue,
    CartesianCircle, CartesianUniverses), which follow C1c's
    ConsistencyNbe.v (CartesianPiSigma) and the experiment
    "Consistency from Dec, on C1c"
    (docs/experiments/consistency-from-dec.md); the computations of
    the normalization function, which those proofs reach by [cbn], are
    fields. The module type and functor follow the reuse pilot
    (`docs/experiments/cubical-reuse.md`, "Variant (b)").

    System: LibCubical. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
Import ListNotations.

(** The row's judgmental equality and booleans, its normalization
    function, the completeness theorem, and the computations of the
    normalization function the row proves by [eq_refl]. *)
Module Type ConsistencyJudgments.
  Parameter Inline cof ty tm : Type.
  Parameter Inline tm_eq : list cof -> list ty -> tm -> tm -> ty -> Prop.
  Parameter Inline TBool : ty.
  Parameter Inline ttrue tfalse : tm.
  Parameter Inline norm : nat -> list ty -> ty -> tm -> option tm.

  Parameter Inline nbe_complete : forall Gamma t u A,
    tm_eq [] Gamma t u A ->
    exists v, (exists n, norm n Gamma A t = Some v)
           /\ (exists n, norm n Gamma A u = Some v).

  (** ** Computations *)
  Parameter Inline norm_0 : forall Gamma A t, norm 0 Gamma A t = None.
  Parameter Inline norm_true : forall n, norm (S n) [] TBool ttrue = Some ttrue.
  Parameter Inline norm_false : forall n, norm (S n) [] TBool tfalse = Some tfalse.
  Parameter Inline true_false : ttrue <> tfalse.
End ConsistencyJudgments.

Module Make (Import R : ConsistencyJudgments).

(** At fuel 0 the normalization function returns [None]; at any other
    fuel it reads [true] and [false] back to themselves, so a common
    normal form is impossible. *)
Theorem consistency : ~ tm_eq [] [] ttrue tfalse TBool.
Proof.
  intros H; pose proof true_false;
    destruct (nbe_complete _ _ _ _ H) as (v & ([|n] & Hn) & ([|m] & Hm));
    rewrite ?norm_0, ?norm_true in Hn; rewrite ?norm_0, ?norm_false in Hm;
    congruence.
Qed.

End Make.
