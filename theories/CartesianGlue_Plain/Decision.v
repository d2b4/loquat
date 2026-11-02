(** Decision of C2-Plain's judgmental equality of terms and of types,
    under no cofibration hypotheses: a well-typed term is related, by
    the normal-form relation of NfOf.v, to its normal form at every fuel
    at which (a′)'s normalization by evaluation (Evaluation.v) returns
    one (Soundness.v); since that relation determines a term up to
    judgmental equality (NfOfUnique.v), two such terms are equal exactly
    when they normalize to the same term; and since a well-typed term
    normalizes at some fuel (NbeCompleteness.v), searching the fuels
    decides equality. Types are compared by their normal types the same
    way, Glue types included, whose normal forms keep their parts. Part
    (r4) of the experiment "Uniqueness of (a′)'s normal forms on
    C2-Plain" (docs/experiments/plainness-uniqueness.md), concluding it.

    Source: Written here, following C2's Decision.v (CartesianGlue) for
    the fragment, after Sterling and Angiuli, Normalization for Cubical
    Type Theory, LICS 2021, arXiv 2101.11479v2, Corollary 47
    (decidability of equality), p. 12. Departures from C2: no term, type
    or context need be plain, and types are compared by their normal
    forms rather than by inversion. The search over fuels is C2's
    [fuel_search] (CartesianGlue's Fuel.v), and the equality of syntax
    C2's SyntaxDec.v, both about what C2-Plain shares with C2.

    System: CartesianGlue_Plain. Layer: algorithms.
    Dependencies: CartesianGlue_Plain.Soundness,
    CartesianGlue_Plain.NbeCompleteness,
    CartesianGlue_Plain.NfOfUnique, CartesianGlue_Plain.Fuel,
    CartesianGlue.Fuel, CartesianGlue.SyntaxDec, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianGlue_Plain Require Export Soundness NbeCompleteness NfOfUnique.
From Loquat.CartesianGlue_Plain Require Import Fuel.
From Loquat.CartesianGlue Require Import SyntaxDec.
From Loquat.CartesianGlue Require Fuel.
Import ListNotations.

(** * Equality by normal forms *)

Theorem tm_eq_norm Gamma t u A :
  has_ty [] Gamma t A -> has_ty [] Gamma u A ->
  tm_eq [] Gamma t u A <->
  exists v, (exists n, norm n Gamma A t = Some v) /\ (exists n, norm n Gamma A u = Some v).
Proof.
  intros Ht Hu; split; [apply nbe_complete |]; intros (v & (n & En) & (m & Em)).
  exact (nf_of_unique _ _ _ _ _ (nbe_sound _ _ _ _ _ Ht En) (nbe_sound _ _ _ _ _ Hu Em)).
Qed.

Theorem ty_eq_norm Gamma A B :
  wf_ty [] Gamma A -> wf_ty [] Gamma B ->
  ty_eq [] Gamma A B <->
  exists T, (exists n, normty n Gamma A = Some T) /\ (exists n, normty n Gamma B = Some T).
Proof.
  intros HA HB; split; [apply nbe_complete_ty |]; intros (T & (n & En) & (m & Em)).
  exact (nfty_of_unique _ _ _ _ (nbe_sound_ty _ _ _ _ HA En) (nbe_sound_ty _ _ _ _ HB Em)).
Qed.

(** * Normal forms found by search *)

Definition norm_found Gamma A t : has_ty [] Gamma t A ->
  {v | exists n, norm n Gamma A t = Some v}.
Proof.
  intros H; apply Loquat.CartesianGlue.Fuel.fuel_search.
  destruct (nbe_norm _ _ _ H) as (v & n & E); now exists n, v.
Defined. (* computes: a search, run by reduction *)

Definition normty_found Gamma A : wf_ty [] Gamma A ->
  {T | exists n, normty n Gamma A = Some T}.
Proof.
  intros H; apply Loquat.CartesianGlue.Fuel.fuel_search.
  destruct (nbe_norm_ty _ _ H) as (T & n & E); now exists n, T.
Defined. (* computes: a search, run by reduction *)

(** * Decision of equality *)

Theorem tm_eq_dec Gamma t u A :
  has_ty [] Gamma t A -> has_ty [] Gamma u A ->
  {tm_eq [] Gamma t u A} + {~ tm_eq [] Gamma t u A}.
Proof.
  intros Ht Hu.
  destruct (norm_found _ _ _ Ht) as [v Ev], (norm_found _ _ _ Hu) as [w Ew].
  destruct (tm_dec v w) as [<- | Hne]; [left | right].
  - apply (tm_eq_norm _ _ _ _ Ht Hu); exists v; exact (conj Ev Ew).
  - intros H; apply (tm_eq_norm _ _ _ _ Ht Hu) in H.
    destruct H as (x & (n & En) & (m & Em)), Ev as (n' & Ev), Ew as (m' & Ew); apply Hne.
    rewrite (norm_fuel_irrel _ _ _ _ _ _ _ Ev En), (norm_fuel_irrel _ _ _ _ _ _ _ Ew Em).
    reflexivity.
Defined. (* computes: a decider, run by reduction *)

Theorem ty_eq_dec Gamma A B :
  wf_ty [] Gamma A -> wf_ty [] Gamma B ->
  {ty_eq [] Gamma A B} + {~ ty_eq [] Gamma A B}.
Proof.
  intros HA HB.
  destruct (normty_found _ _ HA) as [T ET], (normty_found _ _ HB) as [T' ET'].
  destruct (ty_dec T T') as [<- | Hne]; [left | right].
  - apply (ty_eq_norm _ _ _ HA HB); exists T; exact (conj ET ET').
  - intros H; apply (ty_eq_norm _ _ _ HA HB) in H.
    destruct H as (X & (n & En) & (m & Em)), ET as (n' & ET), ET' as (m' & ET'); apply Hne.
    rewrite (normty_fuel_irrel _ _ _ _ _ _ ET En), (normty_fuel_irrel _ _ _ _ _ _ ET' Em).
    reflexivity.
Defined. (* computes: a decider, run by reduction *)

(** * Examples *)

(** [true] and [false] are not equal: their normal forms differ. *)
Example true_false_neq : ~ tm_eq [] [] ttrue tfalse TBool.
Proof.
  intros H; apply tm_eq_norm in H; [| apply T_true, C_nil | apply T_false, C_nil].
  destruct H as (v & (n & En) & (m & Em)).
  assert (E1 : norm 5 [] TBool ttrue = Some ttrue) by (vm_compute; reflexivity).
  assert (E2 : norm 5 [] TBool tfalse = Some tfalse) by (vm_compute; reflexivity).
  pose proof (norm_fuel_irrel _ _ _ _ _ _ _ En E1); pose proof (norm_fuel_irrel _ _ _ _ _ _ _ Em E2).
  congruence.
Qed.
