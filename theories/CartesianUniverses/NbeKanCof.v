(** The Kan predicate of C4's completeness model is invariant under
    cofinally equivalent environments ([ckan_at_cof]), so the Kan
    predicate along the abstraction of a decoding moves along cofinally
    equivalent code environments ([ckan_at_abs_cof]), as the producers
    of the Kan clause at the decodings ([ukel], NbeKanClause.v) need at
    the cofinal closures of [clsame] (C4's Norm, part (n3d8h1d1a),
    docs/plans/c4-norm.md).

    Source: Written here, after C4's NbeKanExt.v, whose [ckan_at_ext]
    moves the predicate along equal environments, with the cofinal
    moves of NbeCofLevels.v's [teq_cof_lvl]; C3 (CartesianCircle) has
    no universes, and needs no such move.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanExt, CartesianUniverses.NbeKanRel,
    CartesianUniverses.NbeCofLevels, CartesianUniverses.NbeComEl,
    CartesianUniverses.Abstraction, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianUniverses Require Import Abstraction NbeCofLevels NbeComEl.
From Loquat.CartesianUniverses Require Export NbeKanExt NbeKanRel.
Import ListNotations.

(** * Relations at cofinally equivalent environments *)

(** Computations related at a closure, moved to a cofinally equivalent
    environment and to cofinally equivalent computations. *)
Lemma cper_cof A rho rho1 delta c c' d d' : cereg rho -> cereg rho1 -> cenv_cof rho rho1 ->
  creg d -> creg d' -> ccof c d -> ccof c' d' -> cper A rho delta c c' -> cper A rho1 delta d d'.
Proof.
  intros G G1 E Rd Rd' Hc Hc' (l & R & D & H).
  destruct (teq_cof_lvl _ _ _ _ _ _ _ _ D G G) as (M & X).
  exists l, R; split; [exact (M _ _ G1 G1 E E) | exact (X _ _ _ _ H Hc Hc' Rd Rd')].
Qed.

(** Equal type closures, moved to cofinally equivalent environments. *)
Lemma cteq_cof l A rho delta A' rho' delta' rho1 rho1' : cereg rho -> cereg rho' ->
  cereg rho1 -> cereg rho1' -> cenv_cof rho rho1 -> cenv_cof rho' rho1' ->
  cteq l A rho delta A' rho' delta' -> cteq l A rho1 delta A' rho1' delta'.
Proof.
  intros G G' G1 G1' E E' (R & D); exists R.
  exact (proj1 (teq_cof_lvl _ _ _ _ _ _ _ _ D G G') _ _ G1 G1' E E').
Qed.

(** * The Kan predicate *)

Theorem ckan_at_cof l A A' rho rho' delta rho2 rho2' :
  cereg rho -> cereg rho' -> cereg rho2 -> cereg rho2' ->
  cenv_cof rho rho2 -> cenv_cof rho' rho2' ->
  ckan_at l A A' rho rho' delta -> ckan_at l A A' rho2 rho2' delta.
Proof.
  intros G G' G2 G2' E E' K r r1 r' r1' a a' t t' b b' Er Er' Ea HA Hb Ht Htb.
  assert (GS : forall sigma E0, cereg E0 -> cereg (cenv_shift sigma E0)) by (intros; apply cereg_shift; assumption).
  assert (ES : forall sigma E0 E1, cenv_cof E0 E1 -> cenv_cof (cenv_shift sigma E1) (cenv_shift sigma E0))
    by (intros; apply cenv_cof_shift, cenv_cof_sym; assumption).
  assert (HA0 : forall sigma x, cteq l A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
      A' (cenv_shift sigma rho') (dscons x (dcomp sigma delta))).
  { intros sigma x.
    exact (cteq_cof _ _ _ _ _ _ _ _ _ (GS _ _ G2) (GS _ _ G2') (GS _ _ G) (GS _ _ G')
      (ES _ _ _ E) (ES _ _ _ E') (HA sigma x)). }
  assert (Hb0 : cper A rho (dscons (dsubst delta r) delta) (ceval b rho delta) (ceval b' rho' delta)).
  { exact (cper_cof _ _ _ _ _ _ _ _ G2 G (cenv_cof_sym _ _ E) (creg_eval _ _ _ G) (creg_eval _ _ _ G')
      (ccof_eval _ _ _ _ G2 G (cenv_cof_sym _ _ E)) (ccof_eval _ _ _ _ G2' G' (cenv_cof_sym _ _ E')) Hb). }
  assert (Ht0 : forall sigma x, Semantics.sat (dcomp sigma delta) a ->
     cper A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
       (ctube t rho delta sigma x) (ctube t' rho' delta sigma x)).
  { intros sigma x Hs.
    exact (cper_cof _ _ _ _ _ _ _ _ (GS _ _ G2) (GS _ _ G) (ES _ _ _ E)
      (creg_eval _ _ _ (GS _ _ G)) (creg_eval _ _ _ (GS _ _ G'))
      (ccof_eval _ _ _ _ (GS _ _ G2) (GS _ _ G) (ES _ _ _ E))
      (ccof_eval _ _ _ _ (GS _ _ G2') (GS _ _ G') (ES _ _ _ E')) (Ht sigma x Hs)). }
  assert (Htb0 : forall sigma, Semantics.sat (dcomp sigma delta) a ->
     cper A (cenv_shift sigma rho) (dscons (dsubst (dcomp sigma delta) r) (dcomp sigma delta))
       (ctube t rho delta sigma (dsubst (dcomp sigma delta) r)) (comp_shift sigma (ceval b rho delta))).
  { intros sigma Hs.
    exact (cper_cof _ _ _ _ _ _ _ _ (GS _ _ G2) (GS _ _ G) (ES _ _ _ E)
      (creg_eval _ _ _ (GS _ _ G)) (creg_shift _ _ (creg_eval _ _ _ G))
      (ccof_eval _ _ _ _ (GS _ _ G2) (GS _ _ G) (ES _ _ _ E))
      (ccof_shift _ _ _ (ccof_eval _ _ _ _ G2 G (cenv_cof_sym _ _ E))) (Htb sigma Hs)). }
  destruct (K r r1 r' r1' a a' t t' b b' Er Er' Ea HA0 Hb0 Ht0 Htb0) as (C1 & C2 & C3).
  assert (CE : ccof (ceval (com A r r' a t b) rho delta) (ceval (com A r r' a t b) rho2 delta))
    by exact (ccof_eval _ _ _ _ G G2 E).
  split; [| split].
  - exact (cper_cof _ _ _ _ _ _ _ _ G G2 E (creg_eval _ _ _ G2) (creg_eval _ _ _ G2') CE
      (ccof_eval _ _ _ _ G' G2' E') C1).
  - intros Ha; exact (cper_cof _ _ _ _ _ _ _ _ G G2 E (creg_eval _ _ _ G2) (creg_eval _ _ _ G2') CE
      (ccof_eval _ _ _ _ G' G2' E') (C2 Ha)).
  - intros Hr; exact (cper_cof _ _ _ _ _ _ _ _ G G2 E (creg_eval _ _ _ G2) (creg_eval _ _ _ G2') CE
      (ccof_eval _ _ _ _ G' G2' E') (C3 Hr)).
Qed.

(** * Along the abstraction of a decoding *)

(** The paths along the line of a family of terms, evaluated in
    environments each below the other, are each below the other, at a
    fuel that does not depend on the term. *)
Lemma cenv_le_tubes (f : nat -> tm) R R1 : cenv_mono R1 -> cenv_le R R1 ->
  cenv_le (fun j => cvtube (ceval (f j) R dvar)) (fun j => cvtube (ceval (f j) R1 dvar)).
Proof.
  intros M H m; destruct (H m) as (m' & H'); exists (Nat.max m m'); intros j.
  apply vle_vtube; intros sigma; apply eval_le; [lia |].
  apply (cenv_le_up R1 m'); [exact M | exact H' | lia].
Qed.

Lemma cenv_cof_abs_env u v P R R1 : creg u -> creg v -> cereg R -> cereg R1 -> cenv_cof R R1 ->
  cenv_cof (abs_env u v P R) (abs_env u v P R1).
Proof.
  intros Ru Rv G G1 [H H']; unfold abs_env.
  assert (T : forall R2, cereg R2 -> cereg (fun j => cvtube (ceval (nth j P abort) R2 dvar)))
    by (intros R2 G2 j; apply creg_cvtube, creg_eval, G2).
  apply cenv_cof_ccons; [exact Ru | exact Ru | | | apply ccof_refl |];
    [apply cereg_ccons; [exact Rv | apply T, G] | apply cereg_ccons; [exact Rv | apply T, G1] |].
  apply cenv_cof_ccons; [exact Rv | exact Rv | apply T, G | apply T, G1 | apply ccof_refl |].
  split; apply cenv_le_tubes; first [assumption | apply cereg_mono; assumption].
Qed.

(** The Kan predicate along the abstraction of a decoding moves along
    cofinally equivalent code environments. *)
Corollary ckan_at_abs_cof l A A' u v R R1 rho' : creg u -> creg v -> cereg R -> cereg R1 -> cereg rho' ->
  cenv_cof R R1 ->
  ckan_at l (ty_abs [] 2 A) A' (abs_env u v (ty_parts [] A) R) rho' dvar ->
  ckan_at l (ty_abs [] 2 A) A' (abs_env u v (ty_parts [] A) R1) rho' dvar.
Proof.
  intros Ru Rv G G1 G' E; apply ckan_at_cof; try assumption;
    [apply cereg_abs_env; assumption | apply cereg_abs_env; assumption
    | apply cenv_cof_abs_env; assumption | apply cenv_cof_refl].
Qed.

(** The same, for the predicate over the derivations of [teq], as the
    clause at the decodings states it. *)
Corollary ckan_rel_abs_cof l A A' u v R R1 rho' : creg u -> creg v -> cereg R -> cereg R1 -> cereg rho' ->
  cenv_cof R R1 ->
  ckan_rel (teq l) (ty_abs [] 2 A) A' (abs_env u v (ty_parts [] A) R) rho' dvar ->
  ckan_rel (teq l) (ty_abs [] 2 A) A' (abs_env u v (ty_parts [] A) R1) rho' dvar.
Proof.
  intros Ru Rv G G1 G' E K.
  apply ckan_rel_iff; [apply cereg_abs_env; assumption | exact G' |].
  apply (ckan_at_abs_cof _ _ _ _ _ R); try assumption.
  apply (proj2 (ckan_rel_iff _ _ _ _ _ _ (cereg_abs_env _ _ _ _ Ru Rv G) G')), K.
Qed.
