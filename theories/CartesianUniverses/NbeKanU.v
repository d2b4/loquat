(** The boundary clauses of the Kan predicate of C4's completeness
    model at a universe (C4's Norm, part (n3d8g7c4b1),
    docs/plans/c4-norm.md): a composition in [TU j] evaluates as
    [com_u], a code of a Glue type along [α ∨ r = r'] (ComU.v), which
    evaluates as its part where its cofibration holds (Evaluation.v,
    NbeGlueReadings.v's [ccof_cglue_on]); so where [α] holds it is its
    tube at the target, and along a trivial direction its base, the
    part's split ([NbeSplit.v]'s [cper_split]) meeting the base where
    the tube meets it. The congruence clause, two compositions related
    at the universe, waits on the relation of [com_u]'s equivalences
    (parts (n3d8g7c4b2) and (n3d8g7c4b3)).

    Source: Written here, following NbeKanBool.v's [bool_rel_com_tube]
    and [bool_rel_com_refl]. C3 (CartesianCircle) has no universes. The
    clauses are the boundary equations [E_com_tube] and [E_com_refl] at
    the universe, read through [E_com_U] and [E_cglue_face]; the
    paper's [com_U] meets them by the face equation of Glue types
    (Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
    Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version, §2.12,
    p. 450). The relation at a universe holds at any environment and
    stage ([cper_univ_move]), so the clauses move freely between them.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianInterval.Decision, CartesianInterval.InstanceLaws,
    CartesianInterval.StageDecisions, CartesianUniverses.ComU,
    CartesianUniverses.EvalSimilar, CartesianUniverses.NbeNeApp,
    CartesianUniverses.NbeSemEl, CartesianUniverses.NbeSplit,
    CartesianUniverses.NbeCperStat, CartesianUniverses.NbeSubstWk,
    CartesianUniverses.NbeCtx, CartesianUniverses.NbeKan,
    CartesianUniverses.NbeGlueReadings, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision InstanceLaws StageDecisions.
From Loquat.CartesianUniverses Require Import ComU EvalSimilar NbeNeApp NbeSemEl NbeSplit NbeCperStat NbeSubstWk NbeCtx.
From Loquat.CartesianUniverses Require Export NbeKan NbeGlueReadings.
Import ListNotations.

(** The relation at a universe does not depend on the closure. *)
Lemma cper_univ_move j rho1 d1 rho2 d2 c c' : cper (TU j) rho1 d1 c c' -> cper (TU j) rho2 d2 c c'.
Proof. intros H; apply cper_univ_iff, (cper_univ_iff j rho1 d1), H. Qed.

(** * The boundary clauses *)

Section ComU.

Variables (j : nat) (r r' : dim) (a : cof) (t t' b b' : tm) (rho rho' : cenv) (delta : stage).
Hypotheses (G : cereg rho) (G' : cereg rho').

Local Notation P := (tsplit a (tm_dsubst1 r' t) (ceq r r') b).

(** Where its cofibration holds, a composition in a universe is
    cofinal with the part of [com_u], a split of the tube at the target
    and the base. *)
Lemma ccof_com_u_part : Semantics.sat delta (cor a (ceq r r')) ->
  ccof (ceval (com (TU j) r r' a t b) rho delta) (ceval P rho delta).
Proof.
  intros Hc.
  refine (ccof_trans _ _ _ (ccof_unfold (com (TU j) r r' a t b) (com_u r r' a t b) rho delta G (fun n e sigma => eq_refl)) _).
  assert (Ed : decide [] (csubst (dcomp dvar delta) (cor a (ceq r r'))) = true)
    by exact (decide_complete _ _ (sat_entails_nil _ _ (sat_later dvar _ _ Hc))).
  pose proof (creg_eval (com_u r r' a t b) _ delta G) as CX.
  pose proof (creg_eval P _ delta G) as CT.
  refine (ccof_trans _ _ _ (ccof_comp_eq _ _ (comp_eq_sym _ _ (comp_eq_shift_dvar _ CX))) _).
  refine (ccof_trans _ _ _ (ccof_cglue_on _ _ _ _ rho delta G dvar Ed) _).
  exact (ccof_comp_eq _ _ (comp_eq_shift_dvar _ CT)).
Qed.

(** The part's first branch, at a later stage, is the tube there. *)
Lemma cper_univ_dsubst1 rho0 d0 c sigma : cper (TU j) rho0 d0 c (ctube t rho delta sigma (dsubst (dcomp sigma delta) r')) ->
  cper (TU j) rho0 d0 c (comp_shift sigma (ceval (tm_dsubst1 r' t) rho delta)).
Proof.
  intros H; pose proof (cereg_shift sigma _ G) as Gs.
  apply (cper_univ_move _ (cenv_shift sigma rho) (dcomp sigma delta)).
  apply (cper_univ_move _ _ _ (cenv_shift sigma rho) (dcomp sigma delta)) in H.
  apply (cper_r_eq _ _ _ _ _ _ Gs (creg_shift _ _ (creg_eval _ _ _ G))
           (comp_eq_sym _ _ (comp_eq_shift_eval _ _ _ _ G))).
  unfold tm_dsubst1.
  refine (cper_r_sim _ _ _ _ _ _ Gs (creg_eval _ _ _ Gs) (fun m => eval_dsubst_sim m t _ _ _) _).
  refine (cper_r_eq _ _ _ _ _ _ Gs (creg_eval _ _ _ Gs) (comp_eq_eval _ _ _ _ _ (ceenv_refl _) _) H).
  apply seq_dsubst1.
Qed.

(** Where its cofibration holds, a composition in a universe is its
    tube at the target. *)
Lemma cper_com_u_tube :
  (forall sigma x, Semantics.sat (dcomp sigma delta) a ->
     cper (TU j) (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
       (ctube t rho delta sigma x) (ctube t' rho' delta sigma x)) ->
  Semantics.sat delta a ->
  cper (TU j) rho (dscons (dsubst delta r') delta)
    (ceval (com (TU j) r r' a t b) rho delta) (ceval t' rho' (dscons (dsubst delta r') delta)).
Proof.
  intros Ht Ha.
  assert (Q : seq (dscons (dsubst delta r') (dcomp dvar delta)) (dscons (dsubst delta r') delta))
    by (intros [| n]; [reflexivity | apply (dcomp_id_l delta n)]).
  pose proof (Ht dvar (dsubst delta r') (sat_later dvar _ _ Ha)) as P0.
  apply (cper_univ_move _ _ _ rho delta) in P0.
  apply (cper_r_eq _ _ _ _ _ _ G (creg_eval _ _ _ G')
           (comp_eq_eval _ _ _ _ _ (ceenv_shift_dvar _ G') Q)) in P0.
  apply (cper_univ_move _ rho delta).
  apply (cper_ccof _ _ _ (comp_shift dvar (ceval (tm_dsubst1 r' t) rho delta))
           (ceval t' rho' (dscons (dsubst delta r') delta)) _ _ G
           (creg_eval _ _ _ G) (creg_eval _ _ _ G')); [| apply ccof_refl |].
  - refine (ccof_trans _ _ _ (ccof_comp_eq _ _ (comp_eq_shift_dvar _ (creg_eval _ _ _ G))) _).
    refine (ccof_trans _ _ _ (ccof_sym _ _ (ccof_split_l _ _ (ceq r r') b _ _ G (sat_entails_nil _ _ Ha))) _).
    exact (ccof_sym _ _ (ccof_com_u_part (or_introl Ha))).
  - apply cper_sym; [exact G |].
    apply cper_univ_dsubst1, (cper_univ_move _ rho delta).
    rewrite dsubst_dcomp, dsubst_id.
    apply cper_sym; [exact G | exact P0].
Qed.

(** Along a trivial direction, a composition in a universe is its
    base. *)
Lemma cper_com_u_refl :
  cper (TU j) rho (dscons (dsubst delta r) delta) (ceval b rho delta) (ceval b' rho' delta) ->
  (forall sigma, Semantics.sat (dcomp sigma delta) a ->
     cper (TU j) (cenv_shift sigma rho) (dscons (dsubst (dcomp sigma delta) r) (dcomp sigma delta))
       (ctube t rho delta sigma (dsubst (dcomp sigma delta) r)) (comp_shift sigma (ceval b rho delta))) ->
  dsubst delta r = dsubst delta r' ->
  cper (TU j) rho (dscons (dsubst delta r') delta)
    (ceval (com (TU j) r r' a t b) rho delta) (ceval b' rho' delta).
Proof.
  intros Hb Htb Er.
  apply (cper_univ_move _ _ _ rho delta) in Hb.
  apply (cper_univ_move _ rho delta).
  apply (cper_ccof _ _ _ (ceval P rho delta) (ceval b' rho' delta) _ _ G (creg_eval _ _ _ G) (creg_eval _ _ _ G'));
    [exact (ccof_sym _ _ (ccof_com_u_part (or_intror Er))) | apply ccof_refl |].
  apply cper_split; [exact G | exact G | exact (cper_trans _ _ _ _ _ _ G (cper_sym _ _ _ _ _ G Hb) Hb) | |].
  - intros sigma Ha.
    assert (Es : dsubst (dcomp sigma delta) r = dsubst (dcomp sigma delta) r')
      by (rewrite !dsubst_dcomp, Er; reflexivity).
    pose proof (Htb sigma (entails_nil_sat _ _ Ha)) as T1; rewrite Es in T1.
    apply (cper_univ_move _ _ _ (cenv_shift sigma rho) (dcomp sigma delta)) in T1.
    pose proof (cper_shift _ _ _ _ _ sigma G Hb) as T2.
    apply cper_sym; [apply cereg_shift, G |].
    apply cper_univ_dsubst1, (cper_univ_move _ (cenv_shift sigma rho) (dcomp sigma delta)).
    apply cper_sym; [apply cereg_shift, G |].
    exact (cper_trans _ _ _ _ _ _ (cereg_shift _ _ G) T1 T2).
  - intros sigma _; exact (cper_shift _ _ _ _ _ sigma G Hb).
Qed.

End ComU.
