(** Soundness of C4-SNe's normalization function: a well-typed term is
    judgmentally equal to its normal form, as computed by the
    normalization function of Evaluation.v, and so is a well-formed
    type, by the fundamental lemma of the computability predicates at
    the identity renaming; with completeness, two well-typed terms are
    equal exactly when their normal forms are the same term, and two
    well-formed types likewise. Normalization at equal types agrees.

    Source: Written here, following CartesianPaths_SNe.Decision
    (C1b-SNe), which follows Sterling and Angiuli, Normalization for
    Cubical Type Theory, LICS 2021, arXiv 2101.11479v2, Theorem 42
    (correctness of normalization), p. 12, part (u4d2) of the
    experiment "Injectivity under a cubical universe"
    (docs/system-map.md, "Experiments"). The soundness here is that a
    term is equal to its normal form; it gives Theorem 42's soundness
    (2), that terms with the same normal form are equal, which with
    completeness (1) is [tm_eq_norm]. Departure: soundness comes
    from the computability predicates of Computability.v, stated at
    the normal type, where C1b-SNe's comes from its Tait normalization
    through completeness and idempotence.

    System: CartesianUniverses_SNe. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses_SNe Require Export CompFundamental.
Import ListNotations.

(** * Soundness *)

Theorem norm_sound Gamma t A : has_ty Gamma t A -> tm_eq Gamma t (norm Gamma A t) A.
Proof.
  intros H; pose proof (proj1 (proj2 (proj2 judg_wf_ctx)) _ _ _ H) as HG.
  set (T := evalty A (env Gamma (fun n => n)) dvar).
  set (v := eval t (env Gamma (fun n => n)) dvar).
  pose proof (has_ty_stm _ _ _ H (fun n => n) Gamma (renv_id Gamma) HG (fuel T v)) as Hc.
  pose proof (wf_ty_sty _ _ (has_ty_wf _ _ _ H) (fun n => n) Gamma (renv_id Gamma) HG
                (fuel T v)) as HA.
  rewrite ty_ren_id, tm_ren_id in Hc; rewrite ty_ren_id in HA.
  exact (reify _ _ _ _ _ _ (tren_ev _ _ _) (vren_ev _ _ _) (le_n _) HA Hc).
Qed.

Theorem normty_sound Gamma A : wf_ty Gamma A -> ty_eq Gamma A (normty Gamma A).
Proof.
  intros H; pose proof (proj1 (proj2 judg_wf_ctx) _ _ H) as HG.
  pose proof (wf_ty_sty _ _ H (fun n => n) Gamma (renv_id Gamma) HG 1) as HA.
  rewrite ty_ren_id in HA; exact (reify_ty _ _ _ _ HA).
Qed.

(** * Equality by normal forms *)

Theorem tm_eq_norm Gamma t u A :
  has_ty Gamma t A -> has_ty Gamma u A ->
  tm_eq Gamma t u A <-> norm Gamma A t = norm Gamma A u.
Proof.
  intros Ht Hu; split; [apply completeness |]; intros E.
  eapply E_trans; [apply norm_sound, Ht |]; rewrite E; apply E_sym, norm_sound, Hu.
Qed.

Theorem ty_eq_normty Gamma A B :
  wf_ty Gamma A -> wf_ty Gamma B ->
  ty_eq Gamma A B <-> normty Gamma A = normty Gamma B.
Proof.
  intros HA HB; split; [apply completeness_ty |]; intros E.
  eapply TE_trans; [apply normty_sound, HA |]; rewrite E; apply TE_sym, normty_sound, HB.
Qed.

(** Normalization at equal types agrees. *)
Lemma norm_ty_eq Gamma A B t : ty_eq Gamma A B -> norm Gamma A t = norm Gamma B t.
Proof.
  intros H; pose proof (ty_eq_model _ _ _ H) as E; unfold norm, fuel.
  rewrite (rdepth_rteq _ _ (E dvar)); apply readback_ext; [exact E | intros; apply req_refl].
Qed.
