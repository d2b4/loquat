(** The Kan predicate of C2's completeness model at [bool]: a
    composition at [bool] is related to one in any line whose head is
    [bool] along the line, which is [bool] or a Glue type whose
    cofibration holds along the line.

    Source: Written here, following C1c's NbeKan.v (CartesianPiSigma),
    whose case at [bool] is NbeComBool.v's [cper_com_bool], with the
    equations read off NbeComRead.v's readings of one composition.
    Departure: the right side is found by induction on it, a Glue type
    whose cofibration holds along the line reducing to its [T]
    (NbeKan.v's [ckan_at_glue_r]), where C1c's is [bool] by its head.

    System: CartesianGlue. Layer: algorithms.
    Dependencies: CartesianGlue.NbeKan, CartesianGlue.NbeNeIf,
    CartesianGlue.NbeReify, CartesianInterval.Semantics,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Semantics Decision.
From Loquat.CartesianGlue Require Export NbeKan.
From Loquat.CartesianGlue Require Import NbeNeIf NbeReify.
Import ListNotations.

(** * The equations at [bool] *)

(** Related computations at [bool] read the same normal forms. *)
Lemma cper_bool_cnf rho delta c c' sigma x : cper TBool rho delta c c' ->
  cnf c sigma x <-> cnf c' sigma x.
Proof.
  intros (_ & _ & _ & _ & N); destruct (N sigma) as (y & H & H').
  split; intros Hx; [rewrite (cnf_unique _ _ _ _ Hx H) | rewrite (cnf_unique _ _ _ _ Hx H')];
    assumption.
Qed.

(** A term at an instance of its line reads, at a stage, what its tube
    reads there. *)
Lemma cnf_tube t rho delta sigma x y : cereg rho ->
  cnf (ceval t rho (dscons x delta)) sigma y <->
  cnf (ctube t rho delta sigma (dsubst sigma x)) dvar y.
Proof.
  intros G; pose proof (creg_eval t rho (dscons x delta) G) as R.
  assert (E : comp_eq (comp_shift sigma (ceval t rho (dscons x delta)))
                (ctube t rho delta sigma (dsubst sigma x))).
  { eapply comp_eq_trans; [apply comp_eq_eval_shift, G |].
    apply comp_eq_eval; [apply ceenv_refl | intros [| n]; reflexivity]. }
  rewrite <- (cnf_sim _ _ _ _ (comp_eq_csim _ _ E)).
  split; [intros H; apply (cnf_seq _ _ _ _ R (seq_sym _ _ (dcomp_id_l sigma)) H)
         | apply cnf_unshift, R].
Qed.

Section Bool.

Variables (r r' : dim) (a : cof) (t t' b b' : tm) (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (Hb : cper TBool rho delta (ceval b rho delta) (ceval b' rho' delta))
  (Ht : forall sigma x, Semantics.sat (dcomp sigma delta) a ->
     cper TBool rho delta (ctube t rho delta sigma x) (ctube t' rho' delta sigma x)).

Let Sb : cper TBool rho delta (ceval b rho delta) (ceval b rho delta) :=
  cper_refl TBool rho delta TBool rho delta _ _ I Hb.

Let St sigma x (Ha : Semantics.sat (dcomp sigma delta) a) :
  cper TBool rho delta (ctube t rho delta sigma x) (ctube t rho delta sigma x) :=
  cper_refl TBool rho delta TBool rho delta _ _ I (Ht sigma x Ha).

(** Along a trivial direction, a composition at [bool] is its base. *)
Lemma cper_com_bool_refl : dsubst delta r = dsubst delta r' ->
  cper TBool rho delta (ceval (com TBool r r' a t b) rho delta) (ceval b' rho' delta).
Proof.
  intros Er.
  apply (cper_bool_move _ _ (ceval b rho delta));
    [apply creg_eval, G | exact (com_rnfs _ _ _ _ _ _ _ G Sb St) | | exact Hb].
  intros sigma x; symmetry; apply (com_read_refl _ _ _ _ _ _ _ G).
  rewrite !dsubst_dcomp, Er; reflexivity.
Qed.

(** Where the cofibration holds, a composition at [bool] is its tube
    at the target. *)
Lemma cper_com_bool_tube :
  (forall sigma, Semantics.sat (dcomp sigma delta) a ->
     cper TBool rho delta (ctube t rho delta sigma (dsubst (dcomp sigma delta) r))
       (comp_shift sigma (ceval b rho delta))) ->
  Semantics.sat delta a ->
  cper TBool rho delta (ceval (com TBool r r' a t b) rho delta)
    (ceval t' rho' (dscons (dsubst delta r') delta)).
Proof.
  intros Htb Ha.
  assert (HaS : forall sigma, Semantics.sat (dcomp sigma delta) a)
    by (intros sigma; exact (sat_mono _ sigma _ Ha)).
  set (x := dsubst delta r').
  assert (P : cper TBool rho delta (ceval t rho (dscons x delta)) (ceval t' rho' (dscons x delta))).
  { assert (Q : seq (dscons x (dcomp dvar delta)) (dscons x delta))
      by (intros [| n]; [reflexivity | apply (dcomp_id_l delta n)]).
    refine (cper_ext TBool _ _ _ _ _ _ _ _ (cereg_shift _ _ G) G (ceenv_shift_id _ G) (seq_refl _)
      (comp_eq_eval _ _ _ _ _ (ceenv_shift_id _ G) Q)
      (comp_eq_eval _ _ _ _ _ (ceenv_shift_id _ G') Q)
      (creg_eval _ _ _ G) (creg_eval _ _ _ G') (Ht dvar x (HaS dvar))). }
  apply (cper_bool_move _ _ (ceval t rho (dscons x delta)));
    [apply creg_eval, G | exact (com_rnfs _ _ _ _ _ _ _ G Sb St) | | exact P].
  intros sigma y; rewrite (cnf_tube _ _ _ _ _ _ G); unfold x; rewrite <- (dsubst_dcomp sigma delta r').
  destruct (stage_cases r r' a (dcomp sigma delta)) as [Er | [(Er & Ea) | (Er & Ea)]].
  - rewrite (com_read_refl _ _ _ _ _ _ _ G _ _ Er), <- Er.
    rewrite (cper_bool_cnf _ _ _ _ _ _ (Htb sigma (HaS sigma))).
    split; [apply cnf_unshift, creg_eval, G |].
    intros H; apply (cnf_seq _ _ _ _ (creg_eval _ _ _ G) (seq_sym _ _ (dcomp_id_l sigma)) H).
  - symmetry; apply (com_read_tube _ _ _ _ _ _ _ G _ _ Er Ea).
  - exfalso; exact (Ea (HaS sigma)).
Qed.

End Bool.

(** * The predicate at [bool] *)

Lemma ckan_at_bool rho rho' delta : cereg rho -> cereg rho' ->
  ckan_at TBool TBool rho rho' delta.
Proof.
  intros G G' r r1 r' r1' a a' t t' b b' Er Er' Ea HA Hb Ht Htb.
  assert (Htb' : forall sigma, Semantics.sat (dcomp sigma delta) a ->
    cper TBool rho delta (ctube t' rho' delta sigma (dsubst (dcomp sigma delta) r))
      (comp_shift sigma (ceval b' rho' delta))).
  { intros sigma Ha.
    pose proof (cper_shift TBool rho delta _ _ sigma G Hb) as T3.
    exact (cper_trans TBool rho delta TBool rho delta _ _ _ I
      (cper_sym TBool rho delta TBool rho delta _ _ I (Ht sigma _ Ha))
      (cper_trans TBool rho delta TBool rho delta _ _ _ I (Htb sigma Ha) T3)). }
  split; [| split].
  - pose proof (cper_com_bool r r' a t t' b b' rho rho' delta G G' Hb Ht Htb Htb') as P.
    assert (Ea' : forall theta, Semantics.sat theta (csubst delta a) <->
                                Semantics.sat theta (csubst delta a'))
      by (intros theta; rewrite !sat_csubst; apply Ea).
    pose proof (com_bool_cof r r' r1 r1' a a' t' b' rho' delta Er Er' Ea') as Ec.
    exact (cper_r_eq _ _ _ _ _ _ G (creg_eval _ _ _ G') Ec P).
  - exact (cper_com_bool_tube r r' a t t' b b' rho rho' delta G G' Hb Ht Htb).
  - exact (cper_com_bool_refl r r' a t t' b b' rho rho' delta G Hb Ht).
Qed.

(** A right side whose head is [bool] along the line is [bool], or a
    Glue type whose cofibration holds along the line. *)
Theorem ckan_bool : ckan TBool.
Proof.
  intros A'; induction A' as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1 | c T IHT f B IHB];
    intros rho rho' delta G G'; [exact (ckan_at_bool _ _ _ G G') | ..].
  1-3: intros r r1 r' r1' a a' t t' b b' Er Er' Ea HA; specialize (HA dvar d0);
       simpl in HA; contradiction.
  destruct (decide [] (csubst delta (call c))) eqn:Hc;
    [exact (ckan_at_glue_r _ _ _ _ _ _ _ _ G G' Hc (IHT _ _ _ G G')) |].
  intros r r1 r' r1' a a' t t' b b' Er Er' Ea HA; exfalso.
  specialize (HA dshift (dvar 0)); cbn [cteq ty_head] in HA.
  destruct (decide [] (csubst (dscons (dvar 0) (dcomp dshift delta)) c)) eqn:Hd;
    [| exact HA].
  enough (E : decide [] (csubst delta (call c)) = true) by congruence.
  apply decide_complete; cbn [csubst]; apply E_all_intro; exact (decide_sound _ _ Hd).
Qed.
