(** What C4's normal forms as a relation (NfOf.v) read of normalization
    by evaluation: two equal types read as one normal type, by
    completeness ([nbety_unique]), and a type reads alike in contexts
    whose types are equal, each variable reflected at its own type
    ([nbety_ctx]). These stand in for C3's inversion of type equality
    (C3's Injectivity.v), which C4 lacks before soundness. Part (n4b) of
    C4's Norm (docs/plans/c4-norm.md).

    Source: Written here. [cenv_per_same] follows NbeSemComplete.v's
    [cenv_per_env] across two contexts.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NfOf,
    CartesianUniverses.NbeCompleteness,
    CartesianUniverses.NbeSemComplete, CartesianUniverses.NbeSemJudg,
    CartesianUniverses.NbeStatTeq, CartesianUniverses.NbeSubst,
    CartesianUniverses.NbeSubstWk, CartesianUniverses.NbeCtx,
    CartesianUniverses.Typing, CartesianUniverses.ContextLaws,
    CartesianUniverses.SyntaxLaws, CartesianUniverses.Evaluation,
    CartesianUniverses.Fuel, CartesianUniverses.DimStability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export NfOf.
From Loquat.CartesianUniverses Require Import NbeCompleteness NbeSemComplete NbeSemJudg NbeStatTeq
  NbeSubst NbeSubstWk NbeCtx Typing ContextLaws SyntaxLaws Evaluation Fuel DimStability.
Import ListNotations.

(** * One normal type for equal types *)

Lemma nbety_fun Gamma A N N' : nbety Gamma A N -> nbety Gamma A N' -> N = N'.
Proof.
  intros (n & Hn) (m & Hm); exact (normty_fuel_irrel _ _ _ _ _ _ Hn Hm).
Qed.

Theorem nbety_unique Gamma A B N N' : ty_eq [] Gamma A B ->
  nbety Gamma A N -> nbety Gamma B N' -> N = N'.
Proof.
  intros H HA HB; destruct (nbe_complete_ty _ _ _ H) as (T & HA' & HB').
  rewrite (nbety_fun _ _ _ _ HA HA'); exact (nbety_fun _ _ _ _ HB' HB).
Qed.

(** * Contexts of equal types *)

Inductive ctx_same : list ty -> list ty -> Prop :=
| cs_nil : ctx_same [] []
| cs_cons Gamma Gamma' A A' :
    ctx_same Gamma Gamma' -> ty_eq [] Gamma A A' -> ctx_same (A :: Gamma) (A' :: Gamma').

Lemma ctx_same_refl Gamma : wf_ctx [] Gamma -> ctx_same Gamma Gamma.
Proof.
  induction Gamma as [| A Gamma IH]; intros HG; [apply cs_nil |].
  inversion HG; subst; apply cs_cons; [auto | now apply TE_refl].
Qed.

Lemma ctx_same_dctx sigma Gamma Gamma' : ctx_same Gamma Gamma' ->
  ctx_same (dctx sigma Gamma) (dctx sigma Gamma').
Proof.
  induction 1 as [| Gamma Gamma' A A' _ IH E]; [apply cs_nil |].
  apply cs_cons; [exact IH | exact (ty_eq_dsubst _ _ _ _ E)].
Qed.

(** The variables of two contexts of equal types, reflected at their
    types, are related at the first. *)
Theorem cenv_per_same Gamma Gamma' : ctx_same Gamma Gamma' ->
  forall xi, cenv_per Gamma dvar (cenv_ctx Gamma xi) (cenv_ctx Gamma' xi).
Proof.
  induction 1 as [| Gamma Gamma' A A' HS IH H]; intros xi; [exact I |].
  set (rho := cenv_ctx Gamma (fun k => xi (S k))).
  set (rho' := cenv_ctx Gamma' (fun k => xi (S k))).
  assert (Gr : cereg rho) by apply cereg_cenv_ctx.
  assert (Gr' : cereg rho') by apply cereg_cenv_ctx.
  pose proof (IH (fun k => xi (S k))) as E.
  split; [exact E |].
  change (cper A rho dvar (creflect A rho dvar (var (xi 0))) (creflect A' rho' dvar (var (xi 0)))).
  assert (Rc : creg (creflect A rho dvar (var (xi 0))))
    by exact (cereg_cenv_ctx (A :: Gamma) xi 0).
  assert (Rc' : creg (creflect A' rho' dvar (var (xi 0))))
    by exact (cereg_cenv_ctx (A' :: Gamma') xi 0).
  pose proof (proj1 (proj1 (proj2 (proj2 (proj2 cfundamental))) _ _ _ _ H) dvar) as Hs.
  rewrite dctx_id, !ty_dsubst_id in Hs; destruct Hs as (_ & l & Hl).
  assert (Hsat : Instances.sat dvar []) by apply Instances.sat_nil.
  assert (Ec : csub_per Gamma dvar var rho var rho')
    by exact (csub_per_cenv _ _ _ _ Gr Gr' (fun k => k) E).
  destruct (Hl _ _ _ _ _ Hsat Gr Gr' Ec) as (R & D); rewrite !ty_subst_id in D.
  apply (cper_iff _ _ _ _ _ _ _ _ _ _ Gr Gr' D).
  destruct (teq_stat_levels _ _ _ _ _ _ _ _ D Gr Gr') as (Hr & _).
  apply (Hr _ _ Rc Rc'); intros sigma; left; exists (var (xi 0)).
  destruct (teq_shift_lvl _ _ _ _ _ _ _ _ D Gr Gr' sigma) as (R' & D' & _).
  assert (Gs : cereg (cenv_shift sigma rho)) by apply cereg_shift, Gr.
  assert (Gs' : cereg (cenv_shift sigma rho')) by apply cereg_shift, Gr'.
  split; [split; [intros [He | He]; discriminate | intros [He | (r & He)]; discriminate] |].
  split.
  - exists A, (cenv_shift sigma rho), (dcomp sigma dvar), R'.
    split; [exact Gs | split; [exact (teq_refl_lvl _ _ _ _ _ _ _ _ Gs Gs' D') | exact (rcof_refl _)]].
  - exists A', (cenv_shift sigma rho'), (dcomp sigma dvar), R'.
    split; [exact Gs' | split; [exact D' | exact (rcof_refl _)]].
Qed.

(** A type reads alike in contexts of equal types. *)
Theorem nbety_ctx Gamma Gamma' A N : ctx_same Gamma Gamma' -> wf_ty [] Gamma A ->
  nbety Gamma A N -> nbety Gamma' A N.
Proof.
  intros HS HA HN.
  set (rho := cenv_ctx Gamma (fun k => k)); set (rho' := cenv_ctx Gamma' (fun k => k)).
  assert (Gr : cereg rho) by apply cereg_cenv_ctx.
  assert (Gr' : cereg rho') by apply cereg_cenv_ctx.
  pose proof (proj1 (proj1 (proj2 (proj2 (proj2 cfundamental))) _ _ _ _ (TE_refl _ _ _ HA)) dvar) as Hs.
  rewrite dctx_id, !ty_dsubst_id in Hs; destruct Hs as (_ & l & Hl).
  assert (Hsat : Instances.sat dvar []) by apply Instances.sat_nil.
  assert (Ec : csub_per Gamma dvar var rho var rho')
    by exact (csub_per_cenv _ _ _ _ Gr Gr' (fun k => k) (cenv_per_same _ _ HS _)).
  destruct (Hl _ _ _ _ _ Hsat Gr Gr' Ec) as (R & D); rewrite !ty_subst_id in D.
  destruct (teq_stat_levels _ _ _ _ _ _ _ _ D Gr Gr') as (_ & _ & _ & Hb).
  destruct (proj2 (Hb _ _ _ _ D Gr')) as (T & (n & Hn) & (n' & Hn')).
  assert (HT : nbety Gamma A T) by (exists n; exact Hn).
  rewrite (nbety_fun _ _ _ _ HN HT); exists n'; exact Hn'.
Qed.
