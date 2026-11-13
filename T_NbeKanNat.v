(** The Kan predicate of C5's completeness model at the natural numbers:
    a composition at [nat] is related to one at [nat] at every level
    (NbeComNat.v's [nat_rel_com]), to its tube at the target where its
    cofibration holds, and to its base along a trivial direction; so
    [nat] is Kan at every level ([ckan_at_nat]) and along every line
    ([ckan_line_nat]). A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeKanBool.v at [bool] and
    NbeKanEmpty.v at the empty type.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianTarget Require Import NbeComNat NbeStageCases NbeReflectNat NbePerSym.
From Loquat.CartesianTarget Require Import NbeShiftSumId NbeExtReadings NbeRbS1.

Import ListNotations.

(** * The relation at [nat] *)

Lemma cper_nat_iff rho delta c c' : cereg rho -> cper TNat rho delta c c' <-> nat_rel c c'.
Proof.
  intros G; exact (cper_iff 0 _ _ _ _ _ _ _ c c' G G (teq_nat _ _ rho delta rho delta _ (releq_refl _))).
Qed.

(** Related computations at [nat] read the same normal forms. *)
Lemma nat_rel_cnf c c' sigma x : nat_rel c c' -> cnf c sigma x <-> cnf c' sigma x.
Proof.
  intros (_ & _ & _ & _ & N); destruct (N sigma) as (y & H & H').
  split; intros Hx; [rewrite (cnf_unique _ _ _ _ Hx H) | rewrite (cnf_unique _ _ _ _ Hx H')];
    assumption.
Qed.

(** A regular computation that reads only normal forms, and at each
    stage those of one related at [nat], is related in its place. *)
Lemma nat_rel_move c d c' : creg d -> (forall m sigma, rnfs (d m sigma)) ->
  (forall sigma x, cnf c sigma x <-> cnf d sigma x) -> nat_rel c c' -> nat_rel d c'.
Proof.
  intros Rd Bd E (_ & Rc' & Nc & Nc' & N).
  split; [exact Rd | split; [exact Rc' | split; [| split; [exact Nc' |]]]].
  - apply (cnumeric_same d c); [| exact Bd | exact Nc].
    intros sigma; destruct (N sigma) as (x & H & _); exists x; split; [apply E, H | exact H].
  - intros sigma; destruct (N sigma) as (x & H & H'); exists x; split; [apply E, H | exact H'].
Qed.

(** A composition at [nat] reads equal directions and equivalent
    cofibrations alike. *)
Lemma com_nat_cof r r' r1 r1' a a' t b rho delta :
  dsubst delta r = dsubst delta r1 -> dsubst delta r' = dsubst delta r1' ->
  (forall theta, Semantics.sat theta (csubst delta a) <-> Semantics.sat theta (csubst delta a')) ->
  comp_eq (ceval (com TNat r r' a t b) rho delta) (ceval (com TNat r1 r1' a' t b) rho delta).
Proof.
  intros E1 E2 Ea [| n] sigma; [apply req_refl |].
  unfold ceval; rewrite !eval_com_nat; cbv zeta.
  rewrite !dsubst_dcomp, E1, E2.
  assert (Ea' : forall theta, Semantics.sat theta (csubst (dcomp sigma delta) a) <->
                              Semantics.sat theta (csubst (dcomp sigma delta) a')).
  { intros theta; unfold dcomp; rewrite <- !csubst_comp, !(sat_csubst theta sigma); apply Ea. }
  rewrite (decide_sat_iff _ _ Ea').
  destruct (dim_eqb _ _); [apply req_refl |]; destruct (decide [] _); [apply req_refl |].
  unfold rstuck_nat; destruct (rnfo _); [| apply req_refl].
  rewrite (rcom_nat_canon _ _ _ _ _ (ccanon_sat_iff _ _ Ea')); apply req_refl.
Qed.

(** * The predicate at [nat] *)

Lemma ckan_at_nat l rho rho' delta : cereg rho -> cereg rho' ->
  ckan_at l TNat TNat rho rho' delta.
Proof.
  intros G G' r r1 r' r1' a a' t t' b b' Er Er' Ea _ Hb Ht Htb.
  assert (Gs : forall sigma, cereg (cenv_shift sigma rho)) by (intros; apply cereg_shift, G).
  apply (cper_nat_iff _ _ _ _ G) in Hb.
  assert (Ht0 : forall sigma x, Semantics.sat (dcomp sigma delta) a ->
    nat_rel (ctube t rho delta sigma x) (ctube t' rho' delta sigma x))
    by (intros sigma x Ha; apply (cper_nat_iff _ (dscons x (dcomp sigma delta)) _ _ (Gs sigma)), Ht, Ha).
  assert (Htb0 : forall sigma, Semantics.sat (dcomp sigma delta) a ->
    nat_rel (ctube t rho delta sigma (dsubst (dcomp sigma delta) r))
      (comp_shift sigma (ceval b rho delta)))
    by (intros sigma Ha;
        apply (cper_nat_iff _ (dscons (dsubst (dcomp sigma delta) r) (dcomp sigma delta)) _ _ (Gs sigma)),
          Htb, Ha).
  clear Ht Htb.
  destruct nat_rel_per as (Sy & Tr).
  assert (Htb' : forall sigma, Semantics.sat (dcomp sigma delta) a ->
    nat_rel (ctube t' rho' delta sigma (dsubst (dcomp sigma delta) r))
      (comp_shift sigma (ceval b' rho' delta))).
  { intros sigma Ha.
    pose proof (nat_rel_shift sigma _ _ Hb) as T3.
    exact (Tr _ _ _ (Sy _ _ (Ht0 sigma _ Ha)) (Tr _ _ _ (Htb0 sigma Ha) T3)). }
  pose proof (Tr _ _ _ Hb (Sy _ _ Hb)) as Hbl.
  assert (Htl : forall sigma x, Semantics.sat (dcomp sigma delta) a ->
    nat_rel (ctube t rho delta sigma x) (ctube t rho delta sigma x))
    by (intros sigma x Ha; exact (Tr _ _ _ (Ht0 sigma x Ha) (Sy _ _ (Ht0 sigma x Ha)))).
  pose proof (com_nat_rnfs r r' a t b rho delta G Hbl Htl) as N.
  split; [apply (cper_nat_iff _ _ _ _ G) | split].
  - assert (Ea' : forall theta, Semantics.sat theta (csubst delta a) <->
                                Semantics.sat theta (csubst delta a'))
      by (intros theta; rewrite !sat_csubst; apply Ea).
    pose proof (com_nat_cof r r' r1 r1' a a' t' b' rho' delta Er Er' Ea') as Ec.
    exact (nat_rel_ext _ _ _ _ (nat_rel_com r r' a t t' b b' rho rho' delta G G' Hb Ht0 Htb0 Htb')
      (comp_eq_refl _) Ec (creg_eval _ _ _ G) (creg_eval _ _ _ G')).
  - (* where the cofibration holds, the tube at the target *)
    intros Ha; apply (cper_nat_iff _ _ _ _ G).
    assert (HaS : forall sigma, Semantics.sat (dcomp sigma delta) a)
      by (intros sigma; exact (Semantics.sat_mono _ sigma _ Ha)).
    set (x := dsubst delta r').
    assert (Q : seq (dscons x (dcomp dvar delta)) (dscons x delta))
      by (intros [| n]; [reflexivity | apply (dcomp_id_l delta n)]).
    assert (P : nat_rel (ceval t rho (dscons x delta)) (ceval t' rho' (dscons x delta)))
      by exact (nat_rel_ext _ _ _ _ (Ht0 dvar x (HaS dvar))
        (comp_eq_eval _ _ _ _ _ (ceenv_shift_dvar _ G) Q)
        (comp_eq_eval _ _ _ _ _ (ceenv_shift_dvar _ G') Q)
        (creg_eval _ _ _ G) (creg_eval _ _ _ G')).
    apply (nat_rel_move (ceval t rho (dscons x delta))); [apply creg_eval, G | exact N | | exact P].
    intros sigma y; rewrite (cnf_tube _ _ _ _ _ _ G); unfold x; rewrite <- (dsubst_dcomp sigma delta r').
    destruct (stage_cases r r' a (dcomp sigma delta)) as [Er0 | [(Er0 & Ea0) | (Er0 & Ea0)]].
    + rewrite (com_nat_read_refl _ _ _ _ _ _ _ G _ _ Er0), <- Er0.
      rewrite (nat_rel_cnf _ _ _ _ (Htb0 sigma (HaS sigma))).
      split; [apply cnf_unshift, creg_eval, G |].
      intros H1; apply (cnf_seq _ _ _ _ (creg_eval _ _ _ G) (seq_sym _ _ (dcomp_id_l sigma)) H1).
    + symmetry; apply (com_nat_read_tube _ _ _ _ _ _ _ G _ _ Er0 Ea0).
    + exfalso; exact (Ea0 (HaS sigma)).
  - (* along a trivial direction, the base *)
    intros Er0; apply (cper_nat_iff _ _ _ _ G).
    apply (nat_rel_move (ceval b rho delta)); [apply creg_eval, G | exact N | | exact Hb].
    intros sigma y; symmetry; apply (com_nat_read_refl _ _ _ _ _ _ _ G).
    rewrite !dsubst_dcomp, Er0; reflexivity.
Qed.

Lemma ckan_line_nat phi Gamma l : ckan_line phi Gamma l TNat TNat.
Proof. intros delta tau rho tau' rho' G G' _ _; exact (ckan_at_nat _ _ _ _ G G'). Qed.

