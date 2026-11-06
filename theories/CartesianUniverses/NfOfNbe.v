(** What C4's normal forms as a relation (NfOf.v) read of normalization
    by evaluation: two equal types read as one normal type, by
    completeness ([nbety_unique]), and a type reads alike in contexts
    whose types are equal, each variable reflected at its own type
    ([nbety_ctx]). These stand in for C3's inversion of type equality
    (C3's Injectivity.v), which C4 lacks before soundness. A reading
    also renames along a renaming of the context ([nbety_ren]): the
    environment of the context, renamed, is related to the target's
    read through the renaming. Part (n4b) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here. [cenv_per_same] and [cenv_per_ren] follow
    NbeSemComplete.v's [cenv_per_env] across two contexts.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NfOf,
    CartesianUniverses.NbeCompleteness,
    CartesianUniverses.NbeSemComplete, CartesianUniverses.NbeSemJudg,
    CartesianUniverses.NbeStatTeq, CartesianUniverses.NbeSubst,
    CartesianUniverses.NbeSubstWk, CartesianUniverses.NbeCtx,
    CartesianUniverses.Typing, CartesianUniverses.ContextLaws,
    CartesianUniverses.SyntaxLaws, CartesianUniverses.Evaluation,
    CartesianUniverses.Fuel, CartesianUniverses.DimStability,
    CartesianUniverses.NbeSimLevels, CartesianUniverses.EvalRen,
    CartesianUniverses.ReadingLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianUniverses Require Export NfOf.
From Loquat.CartesianUniverses Require Import NbeCompleteness NbeSemComplete NbeSemJudg NbeStatTeq
  NbeSubst NbeSubstWk NbeCtx Typing ContextLaws SyntaxLaws Evaluation Fuel DimStability NbeSimLevels
  EvalRen ReadingLaws.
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

(** * Renamings *)

(** A variable of a context is reflected at its type, read through a
    weakening of the rest of the context. *)
Lemma cenv_ctx_lookup Delta m B : in_ctx Delta m B -> forall zeta, exists B0 w, B = ty_ren w B0 /\
  cenv_ctx Delta zeta m = creflect B0 (fun k => cenv_ctx Delta zeta (w k)) dvar (var (zeta m)).
Proof.
  induction 1 as [Gamma A | Gamma A B n H IH]; intros zeta.
  - exists A, S; split; reflexivity.
  - destruct (IH (fun k => zeta (S k))) as (B0 & w & -> & E).
    exists B0, (fun k => S (w k)); split; [now rewrite ty_ren_comp | exact E].
Qed.

(** The renamed variables of a context, reflected at their types, are
    related to the variables of the target read through the renaming. *)
Theorem cenv_per_ren Gamma Delta : wf_ctx [] Gamma -> forall xi, ren_ok xi Gamma Delta ->
  cenv_per Gamma dvar (cenv_ctx Gamma xi) (fun k => cenv_ctx Delta (fun j => j) (xi k)).
Proof.
  induction Gamma as [| A Gamma IH]; intros HG xi Hxi; [exact I |].
  inversion HG as [| ? ? ? HG' HA]; subst.
  assert (Hxi' : ren_ok (fun k => xi (S k)) Gamma Delta).
  { intros n B H; pose proof (Hxi _ _ (in_there _ _ A _ H)) as H'; rewrite ty_ren_comp in H'; exact H'. }
  pose proof (IH HG' _ Hxi') as E.
  split; [exact E |].
  destruct (cenv_ctx_lookup _ _ _ (Hxi 0 (ty_ren S A) (in_here _ _)) (fun j => j)) as (B0 & w & Ew & Ec).
  rewrite ty_ren_comp in Ew.
  set (rD := cenv_ctx Delta (fun j => j)) in *.
  set (rho := cenv_ctx Gamma (fun k => xi (S k))) in *.
  change (cper A rho dvar (creflect A rho dvar (var (xi 0))) (rD (xi 0))).
  rewrite Ec.
  assert (Gr : cereg rho) by apply cereg_cenv_ctx.
  assert (GD : cereg rD) by apply cereg_cenv_ctx.
  assert (Gx : cereg (fun k => rD (xi (S k)))) by (intros k; apply GD).
  assert (Gw : cereg (fun k => rD (w k))) by (intros k; apply GD).
  assert (Rc : creg (creflect A rho dvar (var (xi 0)))) by exact (cereg_cenv_ctx (A :: Gamma) xi 0).
  assert (Rc' : creg (creflect B0 (fun k => rD (w k)) dvar (var (xi 0)))) by (rewrite <- Ec; apply GD).
  pose proof (proj1 (proj1 (proj2 (proj2 (proj2 cfundamental))) _ _ _ _ (TE_refl _ _ _ HA)) dvar) as Hs.
  rewrite dctx_id, !ty_dsubst_id in Hs; destruct Hs as (_ & l & Hl).
  assert (Hsat : Instances.sat dvar []) by apply Instances.sat_nil.
  assert (Ec0 : csub_per Gamma dvar var rho var (fun k => rD (xi (S k))))
    by exact (csub_per_cenv _ _ _ _ Gr Gx (fun k => k) E).
  destruct (Hl _ _ _ _ _ Hsat Gr Gx Ec0) as (R & D); rewrite !ty_subst_id in D.
  assert (D1 : teq l A rho dvar (ty_ren (fun k => xi (S k)) A) rD dvar R)
    by exact (proj1 (teq_sim_lvl _ _ _ _ _ _ _ _ D Gr Gx) true _ _ _ _ _ _ Gr GD
                (cclo_sim_refl _ _ _) (cclo_sim_ren_r _ _ _ _)).
  rewrite Ew in D1.
  assert (D2 : teq l A rho dvar B0 (fun k => rD (w k)) dvar R)
    by exact (proj1 (teq_sim_lvl _ _ _ _ _ _ _ _ D1 Gr GD) false _ _ _ _ _ _ Gr Gw
                (cclo_sim_refl _ _ _) (cclo_sim_ren_r _ _ _ _)).
  apply (cper_iff _ _ _ _ _ _ _ _ _ _ Gr Gw D2).
  destruct (teq_stat_levels _ _ _ _ _ _ _ _ D2 Gr Gw) as (Hr & _).
  apply (Hr _ _ Rc Rc'); intros sigma; left; exists (var (xi 0)).
  destruct (teq_shift_lvl _ _ _ _ _ _ _ _ D2 Gr Gw sigma) as (R' & D' & _).
  assert (Gs : cereg (cenv_shift sigma rho)) by apply cereg_shift, Gr.
  assert (Gs' : cereg (cenv_shift sigma (fun k => rD (w k)))) by apply cereg_shift, Gw.
  split; [split; [intros [He | He]; discriminate | intros [He | (r & He)]; discriminate] |].
  split.
  - exists A, (cenv_shift sigma rho), (dcomp sigma dvar), R'.
    split; [exact Gs | split; [exact (teq_refl_lvl _ _ _ _ _ _ _ _ Gs Gs' D') | exact (rcof_refl _)]].
  - exists B0, (cenv_shift sigma (fun k => rD (w k))), (dcomp sigma dvar), R'.
    split; [exact Gs' | split; [exact D' | exact (rcof_refl _)]].
Qed.

(** A context's environment, renamed, is its environment at the renamed
    variables, up to the pointwise equality of readings. *)
Lemma env_req_ctx n Gamma xi : forall zeta,
  env_req (renv xi (env n Gamma zeta)) (env n Gamma (fun k => xi (zeta k))).
Proof.
  induction Gamma as [| A Gamma IH]; intros zeta k sigma; [apply req_refl |].
  destruct k as [| k]; [| exact (IH (fun j => zeta (S j)) k sigma)].
  destruct (eval_rd_ren n) as (_ & _ & _ & _ & _ & _ & _ & H & _).
  exact (H xi A _ _ _ _ (var (zeta 0)) (env_req_venv _ _ _ _ (IH _)) (seq_refl _)).
Qed.

(** A reading renames along a renaming of the context. *)
Theorem nbety_ren xi Gamma Delta A N : ren_ok xi Gamma Delta -> wf_ty [] Gamma A ->
  nbety Gamma A N -> nbety Delta (ty_ren xi A) (ty_ren xi N).
Proof.
  intros Hxi HA (n & Hn).
  set (rho := cenv_ctx Gamma xi); set (rD := cenv_ctx Delta (fun j => j)).
  assert (Gr : cereg rho) by apply cereg_cenv_ctx.
  assert (GD : cereg rD) by apply cereg_cenv_ctx.
  assert (Gx : cereg (fun k => rD (xi k))) by (intros k; apply GD).
  pose proof (proj1 (proj1 (proj2 (proj2 (proj2 cfundamental))) _ _ _ _ (TE_refl _ _ _ HA)) dvar) as Hs.
  rewrite dctx_id, !ty_dsubst_id in Hs; destruct Hs as (_ & l & Hl).
  assert (Hsat : Instances.sat dvar []) by apply Instances.sat_nil.
  assert (Ec : csub_per Gamma dvar var rho var (fun k => rD (xi k)))
    by exact (csub_per_cenv _ _ _ _ Gr Gx (fun k => k) (cenv_per_ren _ _ (wf_ty_wf_ctx _ _ _ HA) _ Hxi)).
  destruct (Hl _ _ _ _ _ Hsat Gr Gx Ec) as (R & D); rewrite !ty_subst_id in D.
  assert (D1 : teq l A rho dvar (ty_ren xi A) rD dvar R)
    by exact (proj1 (teq_sim_lvl _ _ _ _ _ _ _ _ D Gr Gx) true _ _ _ _ _ _ Gr GD
                (cclo_sim_refl _ _ _) (cclo_sim_ren_r _ _ _ _)).
  destruct (teq_stat_levels _ _ _ _ _ _ _ _ D1 Gr GD) as (_ & _ & _ & Hb).
  destruct (proj2 (Hb _ _ _ _ D1 GD)) as (T & (m & Hm) & (m' & Hm')).
  assert (Hr : readback_ty n A (env n Gamma xi) dvar = Some (ty_ren xi N)).
  { pose proof (readback_ty_ext n A _ _ dvar dvar (env_req_ctx n Gamma xi (fun k => k)) (seq_refl _)) as Er.
    unfold normty in Hn; rewrite readback_ty_renv, Hn in Er; exact (eq_sym Er). }
  assert (HT : T = ty_ren xi N).
  { assert (Hm1 : readback_ty m A (env m Gamma xi) dvar = Some T) by exact Hm.
    destruct (Nat.le_ge_cases n m) as [Hle | Hle].
    - rewrite (readback_ty_le _ _ _ _ _ _ _ _ Hle (env_le_env _ _ _ _ Hle) (seq_refl _) Hr) in Hm1; congruence.
    - rewrite (readback_ty_le _ _ _ _ _ _ _ _ Hle (env_le_env _ _ _ _ Hle) (seq_refl _) Hm1) in Hr; congruence. }
  subst T; exists m'; exact Hm'.
Qed.
