(** The parts of the Kan equation of Glue types that compose in a fiber,
    in C5's completeness model: the fiber of [F] over [v] is Kan where
    its base and its line of paths in [B] are, as a Σ type over a path
    type (NbeKanSigma.v, NbeKanPath.v), at a level [l]. A part of C5's
    Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbeKanFiber.v
    (CartesianUniverses), whose header gives the sources.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export NbeKanGlueOn NbeKanSigma NbeKanPath.
From Loquat.CartesianTarget Require Import FiberTyping NbeSimLevels.
Import ListNotations.

(** * Renaming the right closure *)

(** A right closure renamed by [ξ] is the closure under its environment
    read through [ξ]. *)
Lemma cteq_ty_ren_r l A rho delta B xi rho' delta' : cereg rho -> cereg rho' ->
  cteq l A rho delta (ty_ren xi B) rho' delta' <-> cteq l A rho delta B (fun k => rho' (xi k)) delta'.
Proof.
  intros G G'; assert (Gx : cereg (fun k => rho' (xi k))) by (intros k; apply G').
  pose proof (cclo_sim_ren_r B xi rho' delta') as K.
  pose proof (cclo_sim_refl A rho delta) as K0.
  split; intros (R & D); exists R.
  - exact (proj1 (teq_sim_lvl _ _ _ _ _ _ _ _ D G G') false _ _ _ _ _ _ G Gx K0 K).
  - exact (proj1 (teq_sim_lvl _ _ _ _ _ _ _ _ D G Gx) true _ _ _ _ _ _ G G' K0 K).
Qed.

(** * The family of a fiber *)

(** A function into a constant family applied at related arguments. *)
Lemma cper_fun_app T B rho delta F F' x x' : cereg rho ->
  cper (TPi T (ty_ren S B)) rho delta F F' -> cper T rho delta x x' ->
  cper B rho delta (capp F x) (capp F' x').
Proof.
  intros G P1 Px; destruct (cper_reg _ _ _ _ _ Px) as (Rx & _).
  pose proof (cper_pi_app _ _ _ _ _ _ _ _ G P1 Px) as Q.
  exact (proj1 (cper_ty_ren B S _ _ _ _ (cereg_ccons _ _ Rx G)) Q).
Qed.

(** A renamed term reads as the term under the renamed environment. *)
Lemma csim_ren_eval w xi rho delta : csim (ceval (tm_ren xi w) rho delta) (ceval w (fun k => rho (xi k)) delta).
Proof.
  apply csim_eval; intros m; exists xi, dvar; rewrite tm_dsubst_id.
  split; [reflexivity | split; [intros i; reflexivity | intros k; apply vsim_refl]].
Qed.

(** A term renamed past a consed environment reads as the term under
    the environment. *)
Lemma csim_ren_cons w U E D : csim (ceval (tm_ren S w) (ccons U E) D) (ceval w E D).
Proof. exact (csim_ren_eval w S (ccons U E) D). Qed.

(** A fiber is Kan where its base is, also with a dimension inserted,
    and its path type is, with the two dimensions exchanged, as in the
    paper's [HFiber], a Σ type over a path type. *)
Theorem ckan_at_hfiber l T B F v T' B' F' v' rho rho' delta : cereg rho -> cereg rho' ->
  ckan_at l T T' rho rho' delta ->
  (forall sigma y, ckan_at l (ty_dsubst (dup dshift) T) (ty_dsubst (dup dshift) T')
     (cenv_shift sigma rho) (cenv_shift sigma rho') (dscons y (dcomp sigma delta))) ->
  (forall sigma y, ckan_at l (ty_dsubst dswap (ty_dshift B)) (ty_dsubst dswap (ty_dshift B'))
     (cenv_shift sigma rho) (cenv_shift sigma rho') (dscons y (dcomp sigma delta))) ->
  ckan_at l (hfiber T B F v) (hfiber T' B' F' v') rho rho' delta.
Proof.
  intros G G' KT KT1 KB; unfold hfiber.
  apply ckan_at_sigma; [exact G | exact G' | exact KT | exact KT1 |].
  intros u u' _; rewrite !hfiber_path_ty.
  apply ckan_at_path; [exact G | exact G' | exact KB].
Qed.
