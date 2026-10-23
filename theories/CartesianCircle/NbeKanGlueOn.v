(** The Kan predicate of C3's completeness model at a Glue type, the
    cases that need no composition in a Glue type: a left side whose
    cofibration holds along the whole line is Kan as its [T], since
    composition in it evaluates as composition in [T] (Evaluation.v)
    and the line is [T]'s at each of its stages; a right side is Kan as
    its head along the line, which strips the Glue types whose
    cofibration holds along it; and a left side whose cofibration fails
    somewhere along the line is related only to a right side whose head
    along the line is a Glue type off its cofibration too. So the
    predicate at a Glue type reduces to its case at two Glue types whose
    cofibrations fail along the line, where composition is [com_glue]
    on both sides.

    Source: Written here, following C2's NbeKanGlueOn.v (CartesianGlue),
    unchanged; C2's file follows C2's OpenKanGlue.v, whose
    [ocomp_com] reduces [com] at a Glue type whose cofibration holds
    along the line to [com] at its [T] by [E_com_glue_face], read in
    the completeness model of NbePer.v, whose [cteq] reads the right
    side by its head ([ty_head]) at each stage of the line. The head
    along the line is the head at the line's generic point, dimension
    [0] with the stage shifted past it.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeKan, CartesianCircle.NbeSemUnglue,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianCircle Require Export NbeKan.
From Loquat.CartesianCircle Require Import NbeSemUnglue.
Import ListNotations.

(** * The head of a type along a line *)

(** [ty_head_line A δ]: [A] with the Glue types stripped whose
    cofibration holds along the whole line at [δ]. *)
Fixpoint ty_head_line (A : ty) (delta : stage) : ty :=
  match A with
  | TGlue a T _ _ => if decide [] (csubst delta (call a)) then ty_head_line T delta else A
  | _ => A
  end.

(** A cofibration holds along the whole line exactly when it holds at
    the line's generic point. *)
Lemma decide_call_generic c delta :
  decide [] (csubst delta (call c)) = decide [] (csubst (dscons (dvar 0) (dcomp dshift delta)) c).
Proof.
  destruct (decide [] (csubst delta (call c))) eqn:H.
  - symmetry; exact (decide_call_at _ _ dshift (dvar 0) H).
  - destruct (decide [] (csubst (dscons (dvar 0) (dcomp dshift delta)) c)) eqn:Hd; [| reflexivity].
    rewrite <- H; apply decide_complete; cbn [csubst].
    apply E_all_intro; exact (decide_sound _ _ Hd).
Qed.

(** It holds then at every point of the line at [δ] itself. *)
Lemma decide_call_point c delta x : decide [] (csubst delta (call c)) = true ->
  decide [] (csubst (dscons x delta) c) = true.
Proof.
  intros H; pose proof (decide_call_at _ _ dvar x H) as H'.
  rewrite <- H'; f_equal; apply csubst_ext.
  intros [| n]; [reflexivity |]; cbn; unfold dcomp; now rewrite dsubst_id.
Qed.

Lemma ty_head_generic A delta :
  ty_head A (dscons (dvar 0) (dcomp dshift delta)) = ty_head_line A delta.
Proof.
  induction A; try reflexivity; cbn [ty_head ty_head_line].
  rewrite decide_call_generic; destruct (decide _ _); [exact IHA1 | reflexivity].
Qed.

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
Lemma ckan_at_head_r A A' rho rho' delta : cereg rho -> cereg rho' ->
  ckan_at A (ty_head_line A' delta) rho rho' delta -> ckan_at A A' rho rho' delta.
Proof.
  intros G G'; induction A'; cbn [ty_head_line]; try exact (fun K => K).
  destruct (decide [] (csubst delta (call c))) eqn:Hc; [| exact (fun K => K)].
  intros K; exact (ckan_at_glue_r _ _ _ _ _ _ _ _ G G' Hc (IHA'1 K)).
Qed.

(** * The left side on its cofibration *)

(** A left side whose cofibration holds along the line is Kan as its
    [T]: its line, base and tube relate as [T]'s, and its composition
    evaluates as [T]'s. *)
Lemma ckan_at_glue_on_l A' c T f B rho rho' delta : cereg rho -> cereg rho' ->
  decide [] (csubst delta (call c)) = true ->
  ckan_at T A' rho rho' delta -> ckan_at (TGlue c T f B) A' rho rho' delta.
Proof.
  intros G G' Hc K r r1 r' r1' a a' t t' b b' Er Er' Ea HA Hb Ht Htb.
  assert (Hx : forall sigma x, decide [] (csubst (dscons x (dcomp sigma delta)) c) = true)
    by (intros sigma x; exact (decide_call_at _ _ sigma x Hc)).
  assert (HA' : forall sigma x, cteq T (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
                  A' (cenv_shift sigma rho') (dscons x (dcomp sigma delta))).
  { intros sigma x; specialize (HA sigma x); rewrite cteq_head_l in HA |- *.
    cbn [ty_head] in HA; rewrite (Hx sigma x) in HA; exact HA. }
  rewrite (cper_glue_on _ _ _ _ _ _ _ _ (decide_call_point _ _ _ Hc)) in Hb.
  assert (Ht' : forall sigma x, Semantics.sat (dcomp sigma delta) a ->
     cper T (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
       (ctube t rho delta sigma x) (ctube t' rho' delta sigma x)).
  { intros sigma x Hs; specialize (Ht sigma x Hs).
    rewrite (cper_glue_on _ _ _ _ _ _ _ _ (Hx sigma x)) in Ht; exact Ht. }
  assert (Htb' : forall sigma, Semantics.sat (dcomp sigma delta) a ->
     cper T (cenv_shift sigma rho) (dscons (dsubst (dcomp sigma delta) r) (dcomp sigma delta))
       (ctube t rho delta sigma (dsubst (dcomp sigma delta) r))
       (comp_shift sigma (ceval b rho delta))).
  { intros sigma Hs; specialize (Htb sigma Hs).
    rewrite (cper_glue_on _ _ _ _ _ _ _ _ (Hx sigma _)) in Htb; exact Htb. }
  destruct (K r r1 r' r1' a a' t t' b b' Er Er' Ea HA' Hb Ht' Htb') as (P & Q & R).
  pose proof (ccof_sym _ _ (ccof_com_glue_on c T f B r r' a t b rho delta G Hc)) as Hcof.
  pose proof (creg_eval (com (TGlue c T f B) r r' a t b) rho delta G) as Rc.
  rewrite !(cper_glue_on _ _ _ _ _ _ _ _ (decide_call_point _ _ _ Hc)).
  split; [| split].
  - exact (cper_l_ccof _ _ _ _ _ _ G Rc Hcof P).
  - intros Hs; exact (cper_l_ccof _ _ _ _ _ _ G Rc Hcof (Q Hs)).
  - intros E; exact (cper_l_ccof _ _ _ _ _ _ G Rc Hcof (R E)).
Qed.

(** * The left side off its cofibration *)

(** A left side whose cofibration fails somewhere along the line is
    related along it only to a right side whose head along the line is
    a Glue type off its cofibration. *)
Lemma ckan_at_glue_off_l A' c T f B rho rho' delta :
  decide [] (csubst delta (call c)) = false ->
  match ty_head_line A' delta with TGlue _ _ _ _ => False | _ => True end ->
  ckan_at (TGlue c T f B) A' rho rho' delta.
Proof.
  intros Hc HA0 r r1 r' r1' a a' t t' b b' Er Er' Ea HA; exfalso.
  specialize (HA dshift (dvar 0)); cbn [cteq] in HA.
  rewrite ty_head_generic in HA; rewrite decide_call_generic in Hc; rewrite Hc in HA.
  destruct (ty_head_line A' delta); first [exact HA | exact HA0].
Qed.

(** So the predicate at a Glue type reduces to its case at two Glue
    types off their cofibrations along the line. *)
Theorem ckan_at_glue_cases A' c T f B rho rho' delta : cereg rho -> cereg rho' ->
  (decide [] (csubst delta (call c)) = true -> ckan_at T A' rho rho' delta) ->
  (forall c' T' f' B', decide [] (csubst delta (call c)) = false ->
     decide [] (csubst delta (call c')) = false ->
     ckan_at (TGlue c T f B) (TGlue c' T' f' B') rho rho' delta) ->
  ckan_at (TGlue c T f B) A' rho rho' delta.
Proof.
  intros G G' Kon Koff; destruct (decide [] (csubst delta (call c))) eqn:Hc.
  - exact (ckan_at_glue_on_l _ _ _ _ _ _ _ _ G G' Hc (Kon eq_refl)).
  - destruct (ty_head_line A' delta) eqn:Eh;
      try (apply ckan_at_glue_off_l; [exact Hc | rewrite Eh; exact I]).
    apply ckan_at_head_r; [exact G | exact G' |]; rewrite Eh.
    exact (Koff _ _ _ _ eq_refl (ty_head_line_off _ _ _ _ _ _ Eh)).
Qed.
