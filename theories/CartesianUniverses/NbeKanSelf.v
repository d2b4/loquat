(** A right side's Kan predicate with itself, read against a left side,
    in C4's completeness model (C4's Norm, part (n3d8g6c4d2),
    docs/plans/c4-norm.md): the premises of composition at a left side
    against a right side give the right side's premises with itself
    ([ckan_prem_rr]), and the right side's Kan predicate with itself
    then relates its composition, at the left side, to itself, to its
    tube and to its base, and so to the left side's base along a
    trivial direction and to its tube on the cofibration ([rr_kan],
    [rr_base], [rr_tube]). NbeKanEl.v glues the composition at a
    decoding to the right side's from these at its base and tube
    stages.

    Source: Written here, with C4's PER laws (NbeCtx.v), whose
    relations at the two sides of a derivation agree ([cper_teq]).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKan, CartesianUniverses.NbeKanIcomPrem,
    CartesianUniverses.NbeKanFill, CartesianUniverses.NbeSemDsubst,
    CartesianUniverses.NbeCperStat, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Import NbeKan NbeKanIcomPrem NbeKanFill NbeSemDsubst NbeCperStat.
Import ListNotations.

(** * The right side's premises with itself *)

(** The line of the premises at the stage itself. *)
Lemma ckan_prem_line l A A' rho rho' delta r r1 r' r1' a a' t t' b b' x : cereg rho -> cereg rho' ->
  ckan_prem l A A' rho rho' delta r r1 r' r1' a a' t t' b b' ->
  cteq l A rho (dscons x delta) A' rho' (dscons x delta).
Proof.
  intros G G' (_ & _ & _ & HA & _).
  refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G') G G' _ _ _ _
    (HA dvar x)).
  - exact (ceenv_shift_id _ G).
  - apply dscons_seq, dcomp_id_l.
  - exact (ceenv_shift_id _ G').
  - apply dscons_seq, dcomp_id_l.
Qed.

(** The premises against a right side give the right side's premises
    with itself. *)
Lemma ckan_prem_rr l A A' rho rho' delta r r1 r' r1' a a' t t' b b' : cereg rho -> cereg rho' ->
  ckan_prem l A A' rho rho' delta r r1 r' r1' a a' t t' b b' ->
  ckan_prem l A' A' rho' rho' delta r1 r1 r1' r1' a' a' t' t' b' b'.
Proof.
  intros G G' P; pose proof P as (Er & Er' & Ea & HA & Hb & Ht & Htb).
  assert (GS : forall sigma E, cereg E -> cereg (cenv_shift sigma E))
    by (intros; apply cereg_shift; assumption).
  assert (M : forall sigma x u v, cper A (cenv_shift sigma rho) (dscons x (dcomp sigma delta)) u v ->
    cper A' (cenv_shift sigma rho') (dscons x (dcomp sigma delta)) v v).
  { intros sigma x u v H; apply (cper_teq _ _ _ _ _ _ _ _ _ (GS _ _ G) (GS _ _ G') (HA sigma x)).
    exact (cper_refl_r _ _ _ _ _ (GS _ _ G) H). }
  split; [reflexivity |]; split; [reflexivity |]; split; [intros; reflexivity |].
  split; [intros sigma x; exact (cteq_refl _ _ _ _ _ _ _ (GS _ _ G') (GS _ _ G)
    (cteq_sym _ _ _ _ _ _ _ (GS _ _ G) (GS _ _ G') (HA sigma x))) |].
  split; [rewrite <- Er; apply (cper_teq _ _ _ _ _ _ _ _ _ G G'
    (ckan_prem_line _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P)); exact (cper_refl_r _ _ _ _ _ G Hb) |].
  split; [intros sigma x Ha; exact (M _ _ _ _ (Ht sigma x (proj2 (Ea sigma) Ha))) |].
  intros sigma Ha; apply (proj2 (Ea sigma)) in Ha.
  assert (Es : dsubst (dcomp sigma delta) r1 = dsubst (dcomp sigma delta) r)
    by (rewrite !dsubst_dcomp, Er; reflexivity).
  rewrite Es; apply (cper_teq _ _ _ _ _ _ _ _ _ (GS _ _ G) (GS _ _ G') (HA sigma _)).
  refine (cper_trans _ _ _ _ _ _ (GS _ _ G) (cper_sym _ _ _ _ _ (GS _ _ G) (Ht sigma _ Ha))
    (cper_trans _ _ _ _ _ _ (GS _ _ G) (Htb sigma Ha) _)).
  apply (cper_eenv _ _ _ _ _ _ _ (GS _ _ G) (GS _ _ G) (ceenv_refl _) (seq_shift_cons _ _ _)).
  exact (cper_shift _ _ _ _ _ sigma G Hb).
Qed.

(** * The right side's Kan predicate with itself *)

Section RR.

Variables (l : nat) (A A' : ty) (rho rho' : cenv) (delta : stage) (r r1 r' r1' : dim)
  (a a' : cof) (t t' b b' : tm).
Hypotheses (G : cereg rho) (G' : cereg rho')
  (P : ckan_prem l A A' rho rho' delta r r1 r' r1' a a' t t' b b')
  (KR : ckan_at l A' A' rho' rho' delta).

Let D := dscons (dsubst delta r') delta.
Let R := ceval (com A' r1 r1' a' t' b') rho' delta.

(** The right side's composition, related to itself and to its tube
    and base by its Kan predicate with itself, at the left side. *)
Lemma rr_kan : cper A rho D R R /\ (Semantics.sat delta a -> cper A rho D R (ceval t' rho' D)) /\
  (dsubst delta r = dsubst delta r' -> cper A rho D R (ceval b' rho' delta)).
Proof.
  pose proof P as (Er & Er' & Ea & _).
  destruct (ckan_prem_rr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P) as (E1 & E2 & E3 & E4 & E5 & E6 & E7).
  destruct (KR _ _ _ _ _ _ _ _ _ _ E1 E2 E3 E4 E5 E6 E7) as (K1 & K2 & K3).
  unfold D; rewrite Er'.
  pose proof (fun u v => cper_teq _ _ _ _ _ _ _ u v G G'
    (ckan_prem_line _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dsubst delta r1') G G' P)) as M.
  split; [apply M, K1 | split].
  - intros Ha; apply M, K2.
    apply (Semantics.sat_ext _ _ _ (dcomp_id_l delta)), (Ea dvar),
      (Semantics.sat_ext _ _ _ (dcomp_id_l delta)), Ha.
  - intros Hr; apply M, K3; rewrite <- Er, Hr; reflexivity.
Qed.

(** Along a trivial direction, the base is related to the right
    side's composition. *)
Lemma rr_base : dsubst delta r = dsubst delta r' -> cper A rho D (ceval b rho delta) R.
Proof.
  intros Hr; pose proof P as (_ & _ & _ & _ & Hb & _).
  unfold D; rewrite <- Hr.
  refine (cper_trans _ _ _ _ _ _ G Hb (cper_sym _ _ _ _ _ G _)).
  rewrite Hr; exact (proj2 (proj2 rr_kan) Hr).
Qed.

(** On the cofibration, the tube at the target is. *)
Lemma rr_tube : Semantics.sat delta a -> cper A rho D (ceval t rho D) R.
Proof.
  intros Ha; pose proof P as (_ & _ & _ & _ & _ & Ht & _).
  refine (cper_trans _ _ _ _ _ _ G _ (cper_sym _ _ _ _ _ G (proj1 (proj2 rr_kan) Ha))).
  assert (S0 : seq (dscons (dsubst delta r') (dcomp dvar delta)) D) by (apply dscons_seq, dcomp_id_l).
  refine (cper_move _ _ _ _ _ _ _ _ _ (cereg_shift _ _ G) G (ceenv_shift_id _ G) S0 _ _
    (creg_eval _ _ _ G) (creg_eval _ _ _ G') (Ht dvar (dsubst delta r') _)).
  - apply comp_eq_eval; [exact (ceenv_shift_id _ G) | exact S0].
  - apply comp_eq_eval; [exact (ceenv_shift_id _ G') | exact S0].
  - apply (Semantics.sat_ext _ _ _ (seq_sym _ _ (dcomp_id_l delta))), Ha.
Qed.

End RR.
