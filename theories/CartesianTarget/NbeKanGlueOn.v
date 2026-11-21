(** The Kan predicate of C5's completeness model at a Glue type, the
    cases that need no composition in a Glue type and read C5's syntax:
    a right side is Kan as its head along the line, which strips the
    Glue types whose cofibration holds along it; and a left side whose
    cofibration fails at the line's generic point is related only to a
    right side whose head along the line is a Glue type, or the decoding
    of a code. The third case, a left side whose cofibration holds along
    the whole line, is LibCubical's NbeKan.v's [ckan_at_glue_on_l], which
    NbeModelInstance.v gives at C5. NbeKanGlueAny.v's
    [ckan_at_glue_parts_any] reads these for the predicate at a Glue
    type. A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbeKanGlueOn.v
    (CartesianUniverses), whose header gives the sources.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import NbeStageCases.
From Loquat.CartesianTarget Require Export NbeModelInstance.
Import ListNotations.

(** * The head of a type along a line *)

(** [ty_head_line A δ]: [A] with the Glue types stripped whose
    cofibration holds along the whole line at [δ]. *)
Fixpoint ty_head_line (A : ty) (delta : stage) : ty :=
  match A with
  | TGlue a T _ _ => if decide [] (csubst delta (call a)) then ty_head_line T delta else A
  | _ => A
  end.

(** A head along the line that is a Glue type is off its cofibration
    along the line. *)
Lemma ty_head_line_off A delta a T f B :
  ty_head_line A delta = TGlue a T f B -> decide [] (csubst delta (call a)) = false.
Proof.
  induction A; cbn [ty_head_line]; try discriminate.
  destruct (decide [] (csubst delta (call c))) eqn:E; [exact IHA1 |].
  intros H; injection H as -> _ _ _; exact E.
Qed.

(** * The right side *)

(** A right side is Kan as its head along the line. *)
Lemma ckan_at_head_r l A A' rho rho' delta : cereg rho -> cereg rho' ->
  ckan_at l A (ty_head_line A' delta) rho rho' delta -> ckan_at l A A' rho rho' delta.
Proof.
  intros G G'; induction A'; cbn [ty_head_line]; try exact (fun K => K).
  destruct (decide [] (csubst delta (call c))) eqn:Hc; [| exact (fun K => K)].
  intros K; exact (ckan_at_glue_r _ _ _ _ _ _ _ _ _ G G' Hc (IHA'1 K)).
Qed.

(** * The left side off its cofibration *)

(** A left side whose cofibration fails somewhere along the line is
    related along it to no right side whose head is another type
    former. *)
Lemma ckan_at_glue_off_l l A' c T f B rho rho' delta :
  decide [] (csubst delta (call c)) = false ->
  match A' with TGlue _ _ _ _ | TEl _ => False | _ => True end ->
  ckan_at l (TGlue c T f B) A' rho rho' delta.
Proof.
  intros Hc HA0 r r1 r' r1' a a' t t' b b' Er Er' Ea HA; exfalso.
  destruct (HA dshift (dvar 0)) as (R & D).
  rewrite decide_call_generic in Hc.
  destruct A'; try contradiction; inversion D; subst; congruence.
Qed.
