(** The Kan predicate of C3's completeness model at a valid Glue line
    ([ckan_line], NbeKanLine.v; [ckv], NbeKanValid.v), reduced to its
    case at two Glue types off their cofibrations along the line. The
    predicate reads its right side by its head along the line, in both
    directions; along a line that satisfies [φ], a Glue type whose
    cofibration [φ] entails is stripped, so the head along the line of
    a substituted type is that of its substituted head under [φ]. A
    valid Glue line on its cofibration under [φ] is Kan as its [T]; one
    off it whose cofibration holds along the line at a stage is Kan as
    its [T] under the cofibration, where the right side's cofibration
    holds too; and where neither holds, the pair is the two heads, Glue
    types off their cofibrations.

    Source: Written here, following C2's NbeKanLineGlue.v (CartesianGlue),
    with the circle's case added to its inductions; C2's file is written
    here, following C1c's NbeKanLineAll.v (CartesianPiSigma), whose
    induction on the line this file prepares at Glue types, and C2's
    NbeKanGlueOn.v, whose [ckan_at_glue_cases] it restates at judgment
    level for the Glue types of Angiuli, Brunerie, Coquand, Harper, Hou
    (Favonia) and Licata, Syntax and models of Cartesian cubical type
    theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.11 (p. 448), read in the completeness model of
    NbePer.v at judgment level (NbeSemJudg.v).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeKanLine, CartesianCircle.NbeKanGlueOn,
    CartesianCircle.NbeKanValid, CartesianCircle.NbeSubst,
    CartesianInterval.Decision, CartesianInterval.Instances, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianCircle Require Export NbeKanLine NbeKanGlueOn NbeKanValid.
From Loquat.CartesianCircle Require Import NbeSubst.
Import ListNotations.

(** * The right side by its head *)

(** A right Glue type whose cofibration holds along the line is Kan
    only as its [T] is. *)
Lemma ckan_at_glue_r_inv A c T f B rho rho' delta : cereg rho -> cereg rho' ->
  decide [] (csubst delta (call c)) = true ->
  ckan_at A (TGlue c T f B) rho rho' delta -> ckan_at A T rho rho' delta.
Proof.
  intros G G' Hc K r r1 r' r1' a a' t t' b b' Er Er' Ea HA Hb Ht Htb.
  assert (HA' : forall sigma x, cteq A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
                  (TGlue c T f B) (cenv_shift sigma rho') (dscons x (dcomp sigma delta))).
  { intros sigma x; specialize (HA sigma x); rewrite cteq_head_r in HA |- *.
    cbn [ty_head]; rewrite (decide_call_at _ _ sigma x Hc); exact HA. }
  destruct (K r r1 r' r1' a a' t t' b b' Er Er' Ea HA' Hb Ht Htb) as (P & Q).
  split; [| exact Q].
  exact (cper_r_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G')
           (ccof_com_glue_on _ _ _ _ _ _ _ _ _ _ _ G' Hc) P).
Qed.

Lemma ckan_at_head_r_inv A A' rho rho' delta : cereg rho -> cereg rho' ->
  ckan_at A A' rho rho' delta -> ckan_at A (ty_head_line A' delta) rho rho' delta.
Proof.
  intros G G'; induction A'; cbn [ty_head_line]; try exact (fun K => K).
  destruct (decide [] (csubst delta (call c))) eqn:Hc; [| exact (fun K => K)].
  intros K; exact (IHA'1 (ckan_at_glue_r_inv _ _ _ _ _ _ _ _ G G' Hc K)).
Qed.

(** So two right sides of the same head along the line are Kan
    together. *)
Lemma ckan_at_head_eq A A' A'' rho rho' delta : cereg rho -> cereg rho' ->
  ty_head_line A' delta = ty_head_line A'' delta ->
  ckan_at A A' rho rho' delta -> ckan_at A A'' rho rho' delta.
Proof.
  intros G G' E K; apply ckan_at_head_r; [exact G | exact G' |]; rewrite <- E.
  exact (ckan_at_head_r_inv _ _ _ _ _ G G' K).
Qed.

(** * The head along a line that satisfies the hypotheses *)

(** What [φ] entails holds along a line that satisfies [φ]. *)
Lemma decide_call_entails phi a delta :
  (forall sigma x, Instances.sat (dscons x (dcomp sigma delta)) phi) -> entails phi a ->
  decide [] (csubst delta (call a)) = true.
Proof.
  intros Hs Ha; rewrite decide_call_generic; apply decide_complete.
  exact (Instances.sat_entails _ _ _ (Hs dshift (dvar 0)) Ha).
Qed.

Lemma ty_head_line_at phi tau A delta :
  (forall sigma x, Instances.sat (dscons x (dcomp sigma delta)) phi) ->
  ty_head_line (ty_subst tau A) delta = ty_head_line (ty_subst tau (ty_head_at phi A)) delta.
Proof.
  intros Hs; induction A as [| | | | a T IHT f B _ |]; cbn [ty_head_at]; try reflexivity.
  destruct (decide phi a) eqn:Ha; [| reflexivity].
  rewrite <- IHT; cbn [ty_subst ty_head_line].
  rewrite (decide_call_entails _ _ _ Hs (decide_sound _ _ Ha)); reflexivity.
Qed.

(** * A valid Glue line *)

(** A valid Glue line is Kan where its [T] is, on its cofibration
    under [φ] or under the cofibration, and where its pair of heads,
    Glue types off their cofibrations along the line, is. *)
Theorem ckan_line_glue_cases phi Gamma a T f B A' :
  ckv phi Gamma (TGlue a T f B) A' ->
  (decide phi a = true -> ckan_line phi Gamma T A') ->
  (forall a' T' f' B', decide phi a = false -> ty_head_at phi A' = TGlue a' T' f' B' ->
     ckan_line (a :: phi) Gamma T T') ->
  (forall a' T' f' B', decide phi a = false -> ty_head_at phi A' = TGlue a' T' f' B' ->
     forall delta tau rho tau' rho', cereg rho -> cereg rho' ->
     (forall sigma x, Instances.sat (dscons x (dcomp sigma delta)) phi) ->
     (forall sigma x, csub_per Gamma (dscons x (dcomp sigma delta)) tau (cenv_shift sigma rho)
        tau' (cenv_shift sigma rho')) ->
     decide [] (csubst delta (call a)) = false -> decide [] (csubst delta (call a')) = false ->
     ckan_at (ty_subst tau (TGlue a T f B)) (ty_subst tau' (TGlue a' T' f' B')) rho rho' delta) ->
  ckan_line phi Gamma (TGlue a T f B) A'.
Proof.
  intros (_ & K) Kon KT Koff delta tau rho tau' rho' G G' Hs Ht; cbn [ckv] in K.
  destruct (decide phi a) eqn:Ha.
  { cbn [ty_subst]; apply ckan_at_glue_on_l;
      [exact G | exact G' | exact (decide_call_entails _ _ _ Hs (decide_sound _ _ Ha)) |].
    exact (Kon eq_refl _ _ _ _ _ G G' Hs Ht). }
  destruct (ty_head_at phi A') as [| | | | a' T' f' B' |] eqn:Eh; try contradiction.
  destruct K as (E1 & E2 & _).
  destruct (decide [] (csubst delta (call a))) eqn:Hca.
  - (* The cofibration holds along the line at the stage. *)
    assert (Hs1 : forall sigma x, Instances.sat (dscons x (dcomp sigma delta)) (a :: phi)).
    { intros sigma x; apply Instances.sat_cons; [exact (Hs sigma x) |].
      exact (decide_sound _ _ (decide_call_at _ _ sigma x Hca)). }
    cbn [ty_subst]; apply ckan_at_glue_on_l; [exact G | exact G' | exact Hca |].
    apply (ckan_at_head_eq _ (ty_subst tau' T') _ _ _ _ G G');
      [| exact (KT _ _ _ _ eq_refl eq_refl _ _ _ _ _ G G' Hs1 Ht)].
    rewrite (ty_head_line_at _ _ A' _ Hs), Eh; cbn [ty_subst ty_head_line].
    rewrite (decide_call_entails _ _ _ Hs1 E1); reflexivity.
  - (* Neither cofibration holds along the line at the stage. *)
    apply ckan_at_head_r; [exact G | exact G' |].
    rewrite (ty_head_line_at _ _ A' _ Hs), Eh; cbn [ty_subst ty_head_line].
    destruct (decide [] (csubst delta (call a'))) eqn:Hca'.
    { assert (Hs1 : forall sigma x, Instances.sat (dscons x (dcomp sigma delta)) (a' :: phi)).
      { intros sigma x; apply Instances.sat_cons; [exact (Hs sigma x) |].
        exact (decide_sound _ _ (decide_call_at _ _ sigma x Hca')). }
      rewrite (decide_call_entails _ _ _ Hs1 E2) in Hca; discriminate. }
    exact (Koff _ _ _ _ eq_refl eq_refl _ _ _ _ _ G G' Hs Ht Hca Hca').
Qed.
