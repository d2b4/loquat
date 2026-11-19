(** Closed terms of C5 without free dimension names, the first step
    toward C5's consistency: no closed term of the empty type (part (c1)
    of docs/plans/c5-cons.md). C5's dimension names are not scoped by a
    context, so a closed term may name dimensions, and a composition
    over a cofibration naming them may be stuck there even with no term
    variable: closed neutral forms exist (NormalForms.v's [ne_com]).
    Substituting [0] for every name ([dzero]) keeps a closed term's
    typing (DimStability.v's [judg_dsubst]) and leaves no free name
    ([tm_dfree], a term that every dimension substitution fixes): a
    closed term of a type that names no dimension gives one with no
    free name ([closed_dfree]), and of the empty type in particular
    ([empty_dfree]).

    Source: Written here, following C5's DimStability.v, whose
    dimension substitution it takes at the constant substitution.

    System: CartesianTarget. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import SyntaxLaws DimStability.
Import ListNotations.

(** * Terms and types without free names *)

(** [tm_dfree t]: every dimension substitution fixes [t], so that [t]
    names no free dimension. *)
Definition tm_dfree (t : tm) : Prop := forall sigma, tm_dsubst sigma t = t.
Definition ty_dfree (A : ty) : Prop := forall sigma, ty_dsubst sigma A = A.

(** The substitution of [0] for every name. *)
Definition dzero : nat -> dim := fun _ => d0.

(** After [dzero], no name is free. *)
Lemma tm_dfree_dzero t : tm_dfree (tm_dsubst dzero t).
Proof. intros sigma; rewrite (proj2 dsubst_comp_all); reflexivity. Qed.

Lemma ty_dfree_dzero A : ty_dfree (ty_dsubst dzero A).
Proof. intros sigma; rewrite (proj1 dsubst_comp_all); reflexivity. Qed.

(** The empty type names no dimension. *)
Lemma ty_dfree_empty : ty_dfree TEmpty.
Proof. intros sigma; reflexivity. Qed.

(** * Closed terms *)

(** A closed term of a type that names no dimension gives, by [dzero],
    a closed term of that type that names none. *)
Theorem closed_dfree t A : ty_dfree A -> has_ty [] [] t A ->
  has_ty [] [] (tm_dsubst dzero t) A /\ tm_dfree (tm_dsubst dzero t).
Proof.
  intros hA h; split; [|exact (tm_dfree_dzero t)].
  rewrite <- (hA dzero); exact (has_ty_dsubst dzero [] t A h).
Qed.

(** In particular, a closed term of the empty type gives one that
    names no dimension. *)
Corollary empty_dfree t : has_ty [] [] t TEmpty ->
  has_ty [] [] (tm_dsubst dzero t) TEmpty /\ tm_dfree (tm_dsubst dzero t).
Proof. exact (closed_dfree t TEmpty ty_dfree_empty). Qed.
