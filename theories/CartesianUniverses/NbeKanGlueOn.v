(** The Kan predicate of C4's completeness model at a Glue type, the
    cases that need no composition in a Glue type (C4's Norm, part
    (n3d8g5a), docs/plans/c4-norm.md): a left side whose cofibration
    holds along the whole line is Kan as its [T], since composition in
    it evaluates as composition in [T] (Evaluation.v) and the line is
    [T]'s at each of its stages; a right side is Kan as its head along
    the line, which strips the Glue types whose cofibration holds along
    it; and a left side whose cofibration fails at the line's generic
    point is related only to a right side whose head along the line is
    a Glue type, or the decoding of a code. So the predicate at a Glue
    type reduces to its case at two Glue types whose cofibrations fail
    along the line, where composition is [com_glue] on both sides, and
    to the right sides at [TEl], which wait for the predicate at [TEl]
    (part (n3d8g6)).

    Source: Written here, following C3's NbeKanGlueOn.v
    (CartesianCircle), with a level on [ckan_at], unchanged but for
    C4's relations: where C3 reads a Glue type on its cofibration by
    [ty_head] inside [cteq], C4 inverts [teq_glue_l]
    (NbePerUnfold.v's [teq_glue_l_inv]), and a left side off its
    cofibration is related to no right side of another head by
    inversion of [teq_] at the line's generic point. Departure: the
    reduction to two Glue types asks the right side's head along the
    line not a decoding [TEl], by the decision of 2026-11-01 on the Kan
    predicate's level and right sides. C3's file follows C2's
    NbeKanGlueOn.v (CartesianGlue) and C2's OpenKanGlue.v, whose
    [ocomp_com] reduces [com] at a Glue type whose cofibration holds
    along the line to [com] at its [T] by [E_com_glue_face].

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKan,
    CartesianUniverses.NbeUnglueCross, CartesianUniverses.NbePerUnfold,
    CartesianInterval.Decision, CartesianInterval.InstanceLaws,
    CartesianInterval.StageDecisions, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision InstanceLaws StageDecisions.
From Loquat.CartesianUniverses Require Export NbeKan.
From Loquat.CartesianUniverses Require Import NbeUnglueCross NbePerUnfold.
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

(** * The left side on its cofibration *)

(** A left side whose cofibration holds along the line is Kan as its
    [T]: its line, base and tube relate as [T]'s, and its composition
    evaluates as [T]'s. *)
Lemma ckan_at_glue_on_l l A' c T f B rho rho' delta : cereg rho -> cereg rho' ->
  decide [] (csubst delta (call c)) = true ->
  ckan_at l T A' rho rho' delta -> ckan_at l (TGlue c T f B) A' rho rho' delta.
Proof.
  intros G G' Hc K r r1 r' r1' a a' t t' b b' Er Er' Ea HA Hb Ht Htb.
  assert (Hx : forall sigma x, decide [] (csubst (dscons x (dcomp sigma delta)) c) = true)
    by (intros sigma x; exact (decide_call_at _ _ sigma x Hc)).
  assert (Gs : forall sigma, cereg (cenv_shift sigma rho)) by (intros; apply cereg_shift, G).
  assert (HA' : forall sigma x, cteq l T (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
                  A' (cenv_shift sigma rho') (dscons x (dcomp sigma delta))).
  { intros sigma x; destruct (HA sigma x) as (R & D); exists R.
    exact (teq_glue_l_inv l (uels l) _ _ _ _ _ _ _ _ _ _ (Hx sigma x) D). }
  rewrite (cper_glue_on _ _ _ _ _ _ _ _ G (decide_call_point _ _ _ Hc)) in Hb.
  assert (Ht' : forall sigma x, Semantics.sat (dcomp sigma delta) a ->
     cper T (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
       (ctube t rho delta sigma x) (ctube t' rho' delta sigma x)).
  { intros sigma x Hs; specialize (Ht sigma x Hs).
    rewrite (cper_glue_on _ _ _ _ _ _ _ _ (Gs sigma) (Hx sigma x)) in Ht; exact Ht. }
  assert (Htb' : forall sigma, Semantics.sat (dcomp sigma delta) a ->
     cper T (cenv_shift sigma rho) (dscons (dsubst (dcomp sigma delta) r) (dcomp sigma delta))
       (ctube t rho delta sigma (dsubst (dcomp sigma delta) r))
       (comp_shift sigma (ceval b rho delta))).
  { intros sigma Hs; specialize (Htb sigma Hs).
    rewrite (cper_glue_on _ _ _ _ _ _ _ _ (Gs sigma) (Hx sigma _)) in Htb; exact Htb. }
  destruct (K r r1 r' r1' a a' t t' b b' Er Er' Ea HA' Hb Ht' Htb') as (P & Q & R).
  pose proof (ccof_sym _ _ (ccof_com_glue_on c T f B r r' a t b rho delta G Hc)) as Hcof.
  pose proof (creg_eval (com (TGlue c T f B) r r' a t b) rho delta G) as Rc.
  rewrite !(cper_glue_on _ _ _ _ _ _ _ _ G (decide_call_point _ _ _ Hc)).
  split; [| split].
  - exact (cper_l_ccof _ _ _ _ _ _ G Rc Hcof P).
  - intros Hs; exact (cper_l_ccof _ _ _ _ _ _ G Rc Hcof (Q Hs)).
  - intros E; exact (cper_l_ccof _ _ _ _ _ _ G Rc Hcof (R E)).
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

(** So the predicate at a Glue type reduces to its case at two Glue
    types off their cofibrations along the line, where the right side's
    head along the line is not a decoding. *)
Theorem ckan_at_glue_cases l A' c T f B rho rho' delta : cereg rho -> cereg rho' ->
  match ty_head_line A' delta with TEl _ => False | _ => True end ->
  (decide [] (csubst delta (call c)) = true -> ckan_at l T A' rho rho' delta) ->
  (forall c' T' f' B', decide [] (csubst delta (call c)) = false ->
     decide [] (csubst delta (call c')) = false ->
     ckan_at l (TGlue c T f B) (TGlue c' T' f' B') rho rho' delta) ->
  ckan_at l (TGlue c T f B) A' rho rho' delta.
Proof.
  intros G G' HE Kon Koff; destruct (decide [] (csubst delta (call c))) eqn:Hc.
  - exact (ckan_at_glue_on_l _ _ _ _ _ _ _ _ _ G G' Hc (Kon eq_refl)).
  - apply ckan_at_head_r; [exact G | exact G' |].
    destruct (ty_head_line A' delta) eqn:Eh;
      try (apply ckan_at_glue_off_l; [exact Hc | exact I]); [| contradiction].
    exact (Koff _ _ _ _ eq_refl (ty_head_line_off _ _ _ _ _ _ Eh)).
Qed.
