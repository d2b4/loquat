(** A Kan predicate of C1c's completeness model, on computations: a
    line of types is Kan when two compositions in it, along equal
    directions and under equivalent cofibrations, with related lines,
    bases and tubes, and with the left side's tube agreeing with its
    base at the source, are related at the target; when a composition
    is related to its tube at the target where its cofibration holds;
    and when it is related to its base along a trivial direction. This
    file proves the predicate at [bool], and unfolds [com] at Π, Σ and
    path types into the right sides of their equations, from which the
    cases at those types start.

    Source: Written here, following C1c's OpenKan.v, whose predicate
    [kan_comp] this file reads in the completeness model of NbePer.v,
    with the boundary equations [E_com_tube] and [E_com_refl] added,
    since a composition at a path type reads its endpoints by them.
    The case at [bool] is NbeComBool.v's [cper_com_bool], with the
    equations read off NbeComRead.v's readings of one composition.

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.NbeSemComPrem,
    CartesianPiSigma.Typing, CartesianPiSigma.NbeNeIf,
    CartesianPiSigma.NbeReify, CartesianInterval.Semantics,
    CartesianInterval.StageCases, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Semantics StageCases.
From Loquat.CartesianPiSigma Require Export NbeSemComPrem.
From Loquat.CartesianPiSigma Require Import Typing NbeNeIf NbeReify.
Import ListNotations.

(** * The predicate *)

(** [ckan_at A A' ρ ρ' δ]: compositions in the lines [A] under [ρ] and
    [A'] under [ρ'], whose dimension [0] is the direction of
    composition, are related at the target, to their tube at the target
    where the cofibration holds, and to their base along a trivial
    direction. The right side may differ from the left in its
    directions and its cofibration, as the congruence [E_com] allows. *)
Definition ckan_at (A A' : ty) (rho rho' : cenv) (delta : stage) : Prop :=
  forall r r1 r' r1' a a' t t' b b',
  dsubst delta r = dsubst delta r1 -> dsubst delta r' = dsubst delta r1' ->
  (forall sigma, Semantics.sat (dcomp sigma delta) a <-> Semantics.sat (dcomp sigma delta) a') ->
  (forall sigma x, cteq A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
     A' (cenv_shift sigma rho') (dscons x (dcomp sigma delta))) ->
  cper A rho (dscons (dsubst delta r) delta) (ceval b rho delta) (ceval b' rho' delta) ->
  (forall sigma x, Semantics.sat (dcomp sigma delta) a ->
     cper A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
       (ctube t rho delta sigma x) (ctube t' rho' delta sigma x)) ->
  (forall sigma, Semantics.sat (dcomp sigma delta) a ->
     cper A (cenv_shift sigma rho) (dscons (dsubst (dcomp sigma delta) r) (dcomp sigma delta))
       (ctube t rho delta sigma (dsubst (dcomp sigma delta) r))
       (comp_shift sigma (ceval b rho delta))) ->
  cper A rho (dscons (dsubst delta r') delta)
    (ceval (com A r r' a t b) rho delta) (ceval (com A' r1 r1' a' t' b') rho' delta) /\
  (Semantics.sat delta a -> cper A rho (dscons (dsubst delta r') delta)
     (ceval (com A r r' a t b) rho delta) (ceval t' rho' (dscons (dsubst delta r') delta))) /\
  (dsubst delta r = dsubst delta r' -> cper A rho (dscons (dsubst delta r') delta)
     (ceval (com A r r' a t b) rho delta) (ceval b' rho' delta)).

(** [ckan A]: the line [A] is Kan at every right side, environments
    and stage. A line whose type has a family, at Σ or Π, is asked
    [ckan_at] only where its family can be read at the filler, since
    relating [B[F/x]] under [ρ] to [B] under [F] consed to [ρ] is the
    substitution lemma of evaluation that the semantic judgments avoid
    (NbeSubst.v). *)
Definition ckan (A : ty) : Prop :=
  forall A' rho rho' delta, cereg rho -> cereg rho' -> ckan_at A A' rho rho' delta.

(** * Unfolding [com] at Π, Σ and path types *)

(** A term that evaluates as another with one fuel less is cofinal
    with it. *)
Lemma ccof_unfold t u rho delta : cereg rho ->
  (forall n e, eval (S n) t e delta = eval n u e delta) ->
  ccof (ceval t rho delta) (ceval u rho delta).
Proof.
  intros G E; split; intros m; [exists m | exists (S m)]; intros sigma; unfold ceval.
  - destruct m as [| n]; [exact I |]; rewrite E; apply eval_le; [lia | apply env_le_refl].
  - rewrite E; apply eval_le; [lia | apply cat_le; [exact G | lia]].
Qed.

Lemma ccof_com_pi A B r r' a t b rho delta : cereg rho ->
  ccof (ceval (com (TPi A B) r r' a t b) rho delta) (ceval (com_pi A B r r' a t b) rho delta).
Proof. intros G; apply ccof_unfold; [exact G | reflexivity]. Qed.

Lemma ccof_com_sigma A B r r' a t b rho delta : cereg rho ->
  ccof (ceval (com (TSigma A B) r r' a t b) rho delta)
    (ceval (com_sigma A B r r' a t b) rho delta).
Proof. intros G; apply ccof_unfold; [exact G | reflexivity]. Qed.

Lemma ccof_com_path A a0 a1 r r' a t b rho delta : cereg rho ->
  ccof (ceval (com (TPath A a0 a1) r r' a t b) rho delta)
    (ceval (com_path A a0 a1 r r' a t b) rho delta).
Proof. intros G; apply ccof_unfold; [exact G | reflexivity]. Qed.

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

Theorem ckan_bool : ckan TBool.
Proof.
  intros A' rho rho' delta G G' r r1 r' r1' a a' t t' b b' Er Er' Ea HA Hb Ht Htb.
  assert (EA : A' = TBool)
    by (specialize (HA dvar d0); destruct A'; simpl in HA; first [reflexivity | contradiction]).
  subst A'.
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
