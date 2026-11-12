(** Readings above and below a code, or a normal form, in C5's order on
    readings: a reading above a code is a code with the same decoding,
    one below it is [RBot] or such a code, the only reading above a
    normal form is that normal form, and the value that reads [RBot]
    everywhere is below every value. Composition at a decoding
    (NbeComEl.v) moves its readings along the fuel through these. A
    part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's ReadingOrder.v
    (CartesianUniverses), by cases on C5's order on readings
    (FuelOrder.v's [rle] and [vle]). C5's ReadingOrder.v states other
    laws, over any order on readings.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Import FuelOrder.

(** A reading above a code is a code with the same decoding, at a
    pointwise equal stage and a larger environment; one below it is
    [RBot] or such a code with a smaller environment. *)
Lemma rle_code_r A rh de x : rle (RCode A rh de) x ->
  exists rh' de', x = RCode A rh' de' /\ (forall i, de i = de' i) /\ env_le rh rh'.
Proof. destruct x; cbn; try contradiction; intros (-> & Hd & He); exists r, s; auto. Qed.

Lemma rle_code_l x A rh de : rle x (RCode A rh de) ->
  x = RBot \/ exists rh' de', x = RCode A rh' de' /\ (forall i, de' i = de i) /\ env_le rh' rh.
Proof.
  destruct x; cbn; intros H; first [left; reflexivity | contradiction | discriminate H |
    right; destruct H as (-> & Hd & He); exists r, s; auto].
Qed.

(** The only reading above a normal form is that normal form. *)
Lemma rnf_le_inv e x : rle (RNf e) x -> x = RNf e.
Proof. destruct x; cbn; intros H; try contradiction; try exact H. Qed.

(** The value that reads [RBot] everywhere is below every value. *)
Lemma vle_vbot v : vle vbot v.
Proof. intros s; exact I. Qed.
