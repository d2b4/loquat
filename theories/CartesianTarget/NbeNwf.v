(** Well-founded predecessors of the readings of a computation at the
    natural numbers, which the relation at [nat] of C5's completeness
    model asks ([cnumeric], NbeRelations.v), and their laws: inversion,
    readings related or included, and readings from a later stage on.
    A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, for C5's NbeRelations.v. C4 has no natural
    numbers.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianTarget Require Import Computations.

(** * The predicate *)

(** [nwf P]: the readings [P] at the stages have well-founded
    predecessors. Where [P] reads a successor at a stage, the readings
    of its predecessors at the later stages have well-founded
    predecessors in turn. A predecessor can read a longer numeral at a
    later stage than at its own, so without this the predecessors of a
    numeral could go on at later and later stages, and [natrec] could
    not be related stage by stage by induction. *)
Inductive nwf : (stage -> tm -> Prop) -> Prop :=
| nwf_intro P : (forall sigma t, P sigma (tsucc t) -> nwf (fun s u => P (dcomp s sigma) (tsucc u))) ->
    nwf P.

(** * Laws *)

Lemma nwf_inv P : nwf P -> forall sigma t, P sigma (tsucc t) ->
  nwf (fun s u => P (dcomp s sigma) (tsucc u)).
Proof. intros H; destruct H as [P H]; exact H. Qed.

(** Readings related to well-founded ones, by a relation that keeps a
    successor's predecessor, are well-founded. *)
Lemma nwf_rel (R : tm -> tm -> Prop) :
  (forall u t, R (tsucc u) t -> exists u', t = tsucc u' /\ R u u') ->
  forall P, nwf P -> forall Q, (forall sigma t, Q sigma t -> exists t', P sigma t' /\ R t t') -> nwf Q.
Proof.
  intros HR P H; induction H as [P _ IH]; intros Q HQ; constructor; intros sigma t Hq.
  destruct (HQ _ _ Hq) as (t' & Hp & Ht); destruct (HR _ _ Ht) as (u' & -> & _).
  apply (IH sigma u' Hp); intros s u Hq'.
  destruct (HQ _ _ Hq') as (t'' & Hp' & Ht''); destruct (HR _ _ Ht'') as (u'' & -> & Hu'').
  exists u''; split; assumption.
Qed.

Lemma nwf_incl P Q : nwf P -> (forall sigma t, Q sigma t -> P sigma t) -> nwf Q.
Proof.
  intros H HQ; apply (nwf_rel eq) with (P := P); [| exact H |].
  - intros u t <-; exists u; split; reflexivity.
  - intros sigma t Hq; exists t; split; [exact (HQ _ _ Hq) | reflexivity].
Qed.

(** Readings that respect pointwise equal stages stay well-founded
    from a later stage on. *)
Lemma nwf_shift P tau : (forall sigma sigma' t, seq sigma sigma' -> P sigma t -> P sigma' t) ->
  nwf P -> nwf (fun s t => P (dcomp s tau) t).
Proof.
  intros HP H; constructor; intros sigma t Hp.
  apply (nwf_incl _ _ (nwf_inv _ H _ _ Hp)); intros s u Hq.
  exact (HP _ _ _ (dcomp_assoc_seq _ _ _ _ (seq_refl s)) Hq).
Qed.

(** * Examples *)

(** Readings that never read a successor have well-founded
    predecessors. *)
Example nwf_zero : nwf (fun _ t => t = tzero).
Proof. constructor; intros sigma t H; discriminate H. Qed.
