(** The Kan predicate of C4's completeness model at a Glue type, the
    cases that need no composition in a Glue type and read C4's syntax
    (C4's Norm, part (n3d8g5a), docs/plans/c4-norm.md): a right side is
    Kan as its head along the line, which strips the Glue types whose
    cofibration holds along it; and a left side whose cofibration fails
    at the line's generic point is related only to a right side whose
    head along the line is a Glue type, or the decoding of a code. The
    third case, a left side whose cofibration holds along the whole
    line, is LibCubical's NbeKan.v's [ckan_at_glue_on_l], which
    NbeModelInstance.v gives at C4. NbeKanGlueAny.v's
    [ckan_at_glue_parts_any] reads these for the predicate at a Glue
    type.

    Source: Written here, following C3's NbeKanGlueOn.v
    (CartesianCircle), with a level on [ckan_at], unchanged but for
    C4's relations: where C3 reads a Glue type on its cofibration by
    [ty_head] inside [cteq], C4 inverts [teq_glue_l]
    (NbePerUnfold.v's [teq_glue_l_inv]), and a left side off its
    cofibration is related to no right side of another head by
    inversion of [teq_] at the line's generic point; and C3's
    [ckan_at_glue_cases] is left out, since NbeKanGlueAny.v's
    [ckan_at_glue_parts_any] covers it. C3's file follows C2's
    NbeKanGlueOn.v (CartesianGlue) and C2's OpenKanGlue.v, whose
    [ocomp_com] reduces [com] at a Glue type whose cofibration holds
    along the line to [com] at its [T] by [E_com_glue_face]. The case
    on the cofibration, with its inversion of [teq_glue_l], is now
    LibCubical's NbeKan.v's.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision StageDecisions.
From Loquat.CartesianUniverses Require Export NbeModelInstance.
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
