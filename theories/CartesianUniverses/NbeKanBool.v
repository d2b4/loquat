(** The Kan predicate of C4's completeness model at [bool] (C4's Norm,
    part (n3d8g2), docs/plans/c4-norm.md): a composition at [bool] is
    related to one at [bool] at every level, to its tube at the target
    where its cofibration holds, and to its base along a trivial
    direction.

    Source: Written here, following C3's NbeKanBool.v
    (CartesianCircle), unchanged but for its imports and C4's relation
    at [bool], which depends on its environment and stage: the
    equations are proved at [bool_rel] and read at the line's stages
    through NbeCperStat.v's [cper_bool_iff], with [bool_rel_per]'s
    symmetry and transitivity (NbePerSym.v) and NbeSemComPrem.v's
    [bool_rel_move], and C3's [ceenv_shift_id] (C3's
    NbePerShiftGlue.v) is stated here. Departure: C3's [ckan_bool]
    finds the right side by induction on it, a Glue type on its
    cofibration reducing to its [T]; C4's right sides also unfold the
    decoding of a code, whose composition is the composition at the
    decoding's abstraction (Evaluation.v's [vcom_el]), so the right sides that only
    unfold to [bool] wait for the predicate at [TEl] (part (n3d8g6)),
    and this file proves the predicate with [bool] on both sides (the
    decision of 2026-11-01 on the Kan predicate's level and right
    sides). C3's file follows C2's NbeKanBool.v and C1c's NbeKan.v
    (CartesianPiSigma), whose case at [bool] is NbeComBool.v's
    [cper_com_bool], with the equations read off NbeComRead.v's
    readings of one composition.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKan, CartesianUniverses.NbeNeIf,
    CartesianUniverses.NbeCperStat, CartesianUniverses.NbePerSym,
    CartesianUniverses.NbeExtReadings, CartesianUniverses.NbeShiftLaws,
    CartesianInterval.Semantics, CartesianInterval.Decision,
    CartesianInterval.StageCases, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Semantics Decision StageCases.
From Loquat.CartesianUniverses Require Export NbeKan.
From Loquat.CartesianUniverses Require Import NbeNeIf NbeCperStat NbePerSym NbeExtReadings
  NbeShiftLaws.
Import ListNotations.

(** * The equations at [bool] *)

(** Related computations at [bool] read the same normal forms. *)
Lemma bool_rel_cnf c c' sigma x : bool_rel c c' -> cnf c sigma x <-> cnf c' sigma x.
Proof.
  intros (_ & _ & _ & _ & N); destruct (N sigma) as (y & H & H').
  split; intros Hx; [rewrite (cnf_unique _ _ _ _ Hx H) | rewrite (cnf_unique _ _ _ _ Hx H')];
    assumption.
Qed.

(** C3's [ceenv_shift_id] (C3's NbePerShiftGlue.v). *)
Lemma ceenv_shift_id rho : cereg rho -> ceenv (cenv_shift dvar rho) rho.
Proof. intros H k m s; apply rrel_req, (proj2 (H k)), dcomp_id_r. Qed.

(** A term at an instance of its line reads, at a stage, what its tube
    reads there. *)
Lemma cnf_tube t rho delta sigma x y : cereg rho ->
  cnf (ceval t rho (dscons x delta)) sigma y <->
  cnf (ctube t rho delta sigma (dsubst sigma x)) dvar y.
Proof.
  intros G; pose proof (creg_eval t rho (dscons x delta) G) as R.
  assert (E : comp_eq (comp_shift sigma (ceval t rho (dscons x delta)))
                (ctube t rho delta sigma (dsubst sigma x))).
  { eapply comp_eq_trans; [apply comp_eq_shift_eval, G |].
    apply comp_eq_eval; [apply ceenv_refl | intros [| n]; reflexivity]. }
  split; intros H.
  - apply (cnf_ext _ _ _ _ E).
    apply (cnf_seq _ _ _ _ R (seq_sym _ _ (dcomp_id_l sigma)) H).
  - apply cnf_unshift; [exact R |]; exact (cnf_ext _ _ _ _ (comp_eq_sym _ _ E) H).
Qed.

Section Bool.

Variables (r r' : dim) (a : cof) (t t' b b' : tm) (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (Hb : bool_rel (ceval b rho delta) (ceval b' rho' delta))
  (Ht : forall sigma x, Semantics.sat (dcomp sigma delta) a ->
     bool_rel (ctube t rho delta sigma x) (ctube t' rho' delta sigma x)).

Let Sb : bool_rel (ceval b rho delta) (ceval b rho delta) :=
  proj2 bool_rel_per _ _ _ Hb (proj1 bool_rel_per _ _ Hb).

Let St sigma x (Ha : Semantics.sat (dcomp sigma delta) a) :
  bool_rel (ctube t rho delta sigma x) (ctube t rho delta sigma x) :=
  proj2 bool_rel_per _ _ _ (Ht sigma x Ha) (proj1 bool_rel_per _ _ (Ht sigma x Ha)).

(** Along a trivial direction, a composition at [bool] is its base. *)
Lemma bool_rel_com_refl : dsubst delta r = dsubst delta r' ->
  bool_rel (ceval (com TBool r r' a t b) rho delta) (ceval b' rho' delta).
Proof.
  intros Er.
  apply (bool_rel_move (ceval b rho delta));
    [apply creg_eval, G | exact (com_rnfs _ _ _ _ _ _ _ G Sb St) | | exact Hb].
  intros sigma x; symmetry; apply (com_read_refl _ _ _ _ _ _ _ G).
  rewrite !dsubst_dcomp, Er; reflexivity.
Qed.

(** Where the cofibration holds, a composition at [bool] is its tube
    at the target. *)
Lemma bool_rel_com_tube :
  (forall sigma, Semantics.sat (dcomp sigma delta) a ->
     bool_rel (ctube t rho delta sigma (dsubst (dcomp sigma delta) r))
       (comp_shift sigma (ceval b rho delta))) ->
  Semantics.sat delta a ->
  bool_rel (ceval (com TBool r r' a t b) rho delta)
    (ceval t' rho' (dscons (dsubst delta r') delta)).
Proof.
  intros Htb Ha.
  assert (HaS : forall sigma, Semantics.sat (dcomp sigma delta) a)
    by (intros sigma; exact (sat_mono _ sigma _ Ha)).
  set (x := dsubst delta r').
  assert (P : bool_rel (ceval t rho (dscons x delta)) (ceval t' rho' (dscons x delta))).
  { assert (Q : seq (dscons x (dcomp dvar delta)) (dscons x delta))
      by (intros [| n]; [reflexivity | apply (dcomp_id_l delta n)]).
    exact (bool_rel_ext _ _ _ _ (Ht dvar x (HaS dvar))
      (comp_eq_eval _ _ _ _ _ (ceenv_shift_id _ G) Q)
      (comp_eq_eval _ _ _ _ _ (ceenv_shift_id _ G') Q)
      (creg_eval _ _ _ G) (creg_eval _ _ _ G')). }
  apply (bool_rel_move (ceval t rho (dscons x delta)));
    [apply creg_eval, G | exact (com_rnfs _ _ _ _ _ _ _ G Sb St) | | exact P].
  intros sigma y; rewrite (cnf_tube _ _ _ _ _ _ G); unfold x; rewrite <- (dsubst_dcomp sigma delta r').
  destruct (stage_cases r r' a (dcomp sigma delta)) as [Er | [(Er & Ea) | (Er & Ea)]].
  - rewrite (com_read_refl _ _ _ _ _ _ _ G _ _ Er), <- Er.
    rewrite (bool_rel_cnf _ _ _ _ (Htb sigma (HaS sigma))).
    split; [apply cnf_unshift, creg_eval, G |].
    intros H; apply (cnf_seq _ _ _ _ (creg_eval _ _ _ G) (seq_sym _ _ (dcomp_id_l sigma)) H).
  - symmetry; apply (com_read_tube _ _ _ _ _ _ _ G _ _ Er Ea).
  - exfalso; exact (Ea (HaS sigma)).
Qed.

End Bool.

(** * The predicate at [bool] *)

(** [bool] along the line on both sides is Kan, at every level. The
    right sides that only unfold to [bool], Glue types on their
    cofibration and decodings of codes, come with the predicate at
    [TEl] (part (n3d8g6) of C4's Norm). *)
Lemma ckan_at_bool l rho rho' delta : cereg rho -> cereg rho' ->
  ckan_at l TBool TBool rho rho' delta.
Proof.
  intros G G' r r1 r' r1' a a' t t' b b' Er Er' Ea _ Hb Ht Htb.
  assert (Gs : forall sigma, cereg (cenv_shift sigma rho)) by (intros; apply cereg_shift, G).
  rewrite (cper_bool_iff rho (dscons (dsubst delta r) delta) _ _ G) in Hb.
  assert (Ht0 : forall sigma x, Semantics.sat (dcomp sigma delta) a ->
    bool_rel (ctube t rho delta sigma x) (ctube t' rho' delta sigma x))
    by (intros sigma x Ha; apply (cper_bool_iff _ (dscons x (dcomp sigma delta)) _ _ (Gs sigma)), Ht, Ha).
  assert (Htb0 : forall sigma, Semantics.sat (dcomp sigma delta) a ->
    bool_rel (ctube t rho delta sigma (dsubst (dcomp sigma delta) r))
      (comp_shift sigma (ceval b rho delta)))
    by (intros sigma Ha;
        apply (cper_bool_iff _ (dscons (dsubst (dcomp sigma delta) r) (dcomp sigma delta)) _ _ (Gs sigma)),
          Htb, Ha).
  clear Ht Htb.
  destruct bool_rel_per as (Sy & Tr).
  assert (Htb' : forall sigma, Semantics.sat (dcomp sigma delta) a ->
    bool_rel (ctube t' rho' delta sigma (dsubst (dcomp sigma delta) r))
      (comp_shift sigma (ceval b' rho' delta))).
  { intros sigma Ha.
    pose proof (bool_rel_shift sigma _ _ Hb) as T3.
    exact (Tr _ _ _ (Sy _ _ (Ht0 sigma _ Ha)) (Tr _ _ _ (Htb0 sigma Ha) T3)). }
  rewrite !(cper_bool_iff rho (dscons (dsubst delta r') delta) _ _ G).
  split; [| split].
  - assert (P : bool_rel (ceval (com TBool r r' a t b) rho delta)
                  (ceval (com TBool r r' a t' b') rho' delta)).
    { apply (cper_bool_iff _ delta _ _ G).
      apply (cper_com_bool r r' a t t' b b' rho rho' delta G G').
      - apply (cper_bool_iff rho delta _ _ G), Hb.
      - intros sigma x Ha; apply (cper_bool_iff rho delta _ _ G), Ht0, Ha.
      - intros sigma Ha; apply (cper_bool_iff rho delta _ _ G), Htb0, Ha.
      - intros sigma Ha; apply (cper_bool_iff rho delta _ _ G), Htb', Ha. }
    assert (Ea' : forall theta, Semantics.sat theta (csubst delta a) <->
                                Semantics.sat theta (csubst delta a'))
      by (intros theta; rewrite !sat_csubst; apply Ea).
    pose proof (com_bool_cof r r' r1 r1' a a' t' b' rho' delta Er Er' Ea') as Ec.
    exact (bool_rel_ext _ _ _ _ P (comp_eq_refl _) Ec (creg_eval _ _ _ G) (creg_eval _ _ _ G')).
  - exact (bool_rel_com_tube r r' a t t' b b' rho rho' delta G G' Hb Ht0 Htb0).
  - exact (bool_rel_com_refl r r' a t t' b b' rho rho' delta G Hb Ht0).
Qed.
