(** Completeness from semantic equality for C5's completeness model:
    the environment of a context, whose variables, reflected at their
    types, are related to themselves at a context valid at the identity
    stage; the identity substitution under it related to itself; and
    semantically equal terms, and types, normalize alike. A part of
    C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbeSemComplete.v
    (CartesianUniverses), whose header gives the sources.
    Departures: C5's hypotheses are satisfied at a stage in C1a-Conj's
    semantics ([csat] of NbeSat.v); a reflected variable is neutral
    against C5's five canonical forms.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import NbeStatTeq EvalStageExt SubstLaws.
From Loquat.CartesianTarget Require Export NbeSemJudg.
Import ListNotations.

(** * The environment of a context *)

(** The environment of [Γ] at each fuel, whose variable [k] is the
    neutral [var (ξ k)] reflected at its type. *)
Definition cenv_ctx (Gamma : list ty) (xi : nat -> nat) : cenv := fun k m => env m Gamma xi k.

Lemma cereg_cenv_ctx Gamma xi : cereg (cenv_ctx Gamma xi).
Proof.
  intros k; split; [intros m m' Hm; apply (env_le_env m m' Gamma xi Hm) |].
  intros m; apply env_erel.
Qed.

(** The variables of a context, reflected at their types, are related
    to themselves at a context valid at the identity stage. *)
Theorem cenv_per_env Gamma : cctx Gamma dvar ->
  forall xi, cenv_per Gamma dvar (cenv_ctx Gamma xi) (cenv_ctx Gamma xi).
Proof.
  induction Gamma as [| A Gamma IH]; intros HG xi; [exact I |].
  destruct HG as (HG & l & HA).
  set (rho := cenv_ctx Gamma (fun k => xi (S k))).
  assert (Gr : cereg rho) by apply cereg_cenv_ctx.
  pose proof (IH HG (fun k => xi (S k))) as E.
  split; [exact E |].
  change (cper A rho dvar (creflect A rho dvar (var (xi 0))) (creflect A rho dvar (var (xi 0)))).
  assert (Rc : creg (creflect A rho dvar (var (xi 0))))
    by exact (cereg_cenv_ctx (A :: Gamma) xi 0).
  destruct (HA _ _ Gr Gr E) as (R & D).
  apply (cper_iff _ _ _ _ _ _ _ _ _ _ Gr Gr D).
  destruct (teq_stat_levels _ _ _ _ _ _ _ _ D Gr Gr) as (Hr & _).
  apply (Hr _ _ Rc Rc); intros sigma; left; exists (var (xi 0)).
  destruct (teq_shift_lvl _ _ _ _ _ _ _ _ D Gr Gr sigma) as (R' & D' & _).
  assert (C : cneu l (uels l) A (cenv_shift sigma rho) (dcomp sigma dvar)
                (creflect A rho dvar (var (xi 0))) sigma (var (xi 0))).
  { exists A, (cenv_shift sigma rho), (dcomp sigma dvar), R'.
    split; [apply cereg_shift, Gr | split; [exact D' | exact (rcof_refl _)]]. }
  split; [| split; exact C].
  split; [intros [He | [He | [He | [He | (u & He)]]]]; discriminate
         | intros [He | (r & He)]; discriminate].
Qed.

(** * Completeness from semantic equality *)

(** The identity substitution, under the environment of a valid
    context, is related to itself. *)
Lemma csub_per_env Gamma : csctx Gamma dvar ->
  csub_per Gamma dvar var (cenv_ctx Gamma (fun k => k)) var (cenv_ctx Gamma (fun k => k)).
Proof.
  intros HG; pose proof (cereg_cenv_ctx Gamma (fun k => k)) as Gr.
  exact (csub_per_cenv _ _ _ _ Gr Gr (fun k => k) (cenv_per_env _ (csctx_cctx _ _ HG) _)).
Qed.

Theorem csem_complete Gamma t u A : csem_tm_eq [] Gamma t u A ->
  exists v, (exists n, norm n Gamma A t = Some v) /\ (exists n, norm n Gamma A u = Some v).
Proof.
  intros ((HG & HA) & H).
  set (rho := cenv_ctx Gamma (fun k => k)).
  assert (Hs : csat dvar []) by apply csat_nil.
  assert (Gr : cereg rho) by apply cereg_cenv_ctx.
  pose proof (csub_per_env _ (csem_ctx_csctx _ _ _ HG Hs)) as E.
  destruct HA as (l & Hl).
  destruct (Hl _ _ _ _ _ Hs Gr Gr E) as (R & D); pose proof (H _ _ _ _ _ Hs Gr Gr E) as P.
  rewrite ty_subst_id in D, P; rewrite !tm_subst_id in P.
  apply (cper_iff _ _ _ _ _ _ _ _ _ _ Gr Gr D) in P.
  destruct (teq_stat_levels _ _ _ _ _ _ _ _ D Gr Gr) as (_ & _ & _ & Hb).
  destruct (proj1 (Hb _ _ _ _ D Gr) _ _ P) as (v & (n & Hn) & (n' & Hn')).
  exists v; split; [exists n; exact Hn | exists n'; exact Hn'].
Qed.

Theorem csem_complete_ty Gamma A B : csem_ty_eq [] Gamma A B ->
  exists T, (exists n, normty n Gamma A = Some T) /\ (exists n, normty n Gamma B = Some T).
Proof.
  intros (HG & H).
  set (rho := cenv_ctx Gamma (fun k => k)).
  assert (Hs : csat dvar []) by apply csat_nil.
  assert (Gr : cereg rho) by apply cereg_cenv_ctx.
  destruct H as (l & Hl).
  destruct (Hl _ _ _ _ _ Hs Gr Gr (csub_per_env _ (csem_ctx_csctx _ _ _ HG Hs))) as (R & D).
  rewrite !ty_subst_id in D.
  destruct (teq_stat_levels _ _ _ _ _ _ _ _ D Gr Gr) as (_ & _ & _ & Hb).
  destruct (proj2 (Hb _ _ _ _ D Gr)) as (T & (n & Hn) & (n' & Hn')).
  exists T; split; [exists n; exact Hn | exists n'; exact Hn'].
Qed.

(** * Examples *)

(** A term semantically of type [bool] in the empty context
    normalizes at some fuel. *)
Example csem_complete_nil t : csem_has_ty [] [] t TBool ->
  exists v, exists n, norm n [] TBool t = Some v.
Proof.
  intros H; destruct (csem_complete _ _ _ _ H) as (v & Hv & _); exists v; exact Hv.
Qed.
