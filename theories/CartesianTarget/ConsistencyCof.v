(** Cofibrations that name no dimension, for C5's consistency (part
    (c2) of docs/plans/c5-cons.md). A cofibration of C1a-Conj that every
    dimension substitution fixes ([cof_dfree]) holds at every
    substitution or at none, since it holds at one exactly when it holds
    at the substitution of [0] for every name; so one that the empty
    list does not entail holds at none ([dfree_unsat]), and every clause
    of its normal form is absurd ([dfree_nf_absurd]), also after its
    faces' canonical form and the shift past a binder that a stuck
    composition's readback takes (DomainCom.v's [rstuck] reads its
    tube over [nf (cshift (ccanon a))], [dfree_canon_absurd]).

    Source: Written here, following C1a-Conj's Semantics.v ([sat],
    [sat_csubst]), Normal.v ([sat_nf]) and the completeness of
    entailment for the cube model in its Decision.v
    ([entails_complete]).

    System: CartesianTarget. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval_Conj Require Import Syntax Entailment Semantics Normal Decision
  Clauses Faces.
From Loquat.CartesianTarget Require Import ConsistencyNames.
Import ListNotations.

(** [cof_dfree a]: every dimension substitution fixes [a]. *)
Definition cof_dfree (a : cof) : Prop := forall sigma, csubst sigma a = a.

(** A cofibration that names no dimension holds at a substitution
    exactly when it holds at [dzero]. *)
Lemma dfree_sat_dzero a sigma : cof_dfree a -> sat sigma a <-> sat dzero a.
Proof.
  intros h; rewrite <- (h dzero) at 1; rewrite sat_csubst.
  apply sat_ext; intros n; reflexivity.
Qed.

(** One that the empty list does not entail holds at no
    substitution. *)
Theorem dfree_unsat a : cof_dfree a -> ~ entails [] a -> forall sigma, ~ sat sigma a.
Proof.
  intros h hn sigma hs; apply hn, entails_complete; intros tau _.
  exact (proj2 (dfree_sat_dzero a tau h) (proj1 (dfree_sat_dzero a sigma h) hs)).
Qed.

(** Every clause of the normal form of a cofibration that holds at no
    substitution is absurd. *)
Lemma unsat_nf_absurd b : (forall sigma, ~ sat sigma b) ->
  forall C, In C (nf b) -> entails [conj C] cbot.
Proof.
  intros h C hC; apply entails_complete; intros sigma hs; exfalso.
  apply (h sigma), sat_nf; exists C; split; [exact hC|].
  apply sat_conj_iff, hs; left; reflexivity.
Qed.

(** Every clause of the normal form of a cofibration that names no
    dimension and that the empty list does not entail, shifted past a
    binder, is absurd. *)
Corollary dfree_nf_absurd a : cof_dfree a -> ~ entails [] a ->
  forall C, In C (nf (cshift a)) -> entails [conj C] cbot.
Proof.
  intros h hn; apply unsat_nf_absurd; intros sigma hs.
  unfold cshift in hs; rewrite sat_csubst in hs; exact (dfree_unsat a h hn _ hs).
Qed.

(** And so after its faces' canonical form, as a stuck composition's
    readback reads it. *)
Corollary dfree_canon_absurd a : cof_dfree a -> ~ entails [] a ->
  forall C, In C (nf (cshift (ccanon a))) -> entails [conj C] cbot.
Proof.
  intros h hn; apply unsat_nf_absurd; intros sigma hs.
  unfold cshift in hs; rewrite sat_csubst in hs.
  refine (dfree_unsat a h hn _ (entails_sound _ _ (ccanon_entails_r a) _ _)).
  intros c [<- | []]; exact hs.
Qed.
