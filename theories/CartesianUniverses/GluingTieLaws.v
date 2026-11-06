(** The laws of C4's relation between a term under its context's environment
    and a computation (GluingTie.v), at every later stage and renaming: at
    application, the projections and path application, as reification reads
    them under a binder, and the relation of a variable to its reflection. Part
    (n4d1) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, by the decision of 2026-11-05 in
    docs/process/decisions.md on how gluing supplies a type's reading. The
    variable follows [cenv_per_ren] (NfOfNbe.v).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingTie,
    CartesianUniverses.EvalRen, CartesianUniverses.NfOfNbe,
    CartesianUniverses.NbeNeApp, CartesianUniverses.NbePerLeft,
    CartesianUniverses.NbeRenLaws, CartesianUniverses.NbeSemComplete,
    CartesianUniverses.NbeSimLevels, CartesianUniverses.Presupposition,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export GluingTie.
From Loquat.CartesianUniverses Require Import EvalRen NfOfNbe NbeNeApp NbePerLeft NbeRenLaws NbeSemComplete NbeSimLevels Presupposition.
Import ListNotations.

(** * Computations at a later stage and renaming *)

Lemma comp_eq_ren_app xi f x : comp_eq (cren xi (capp f x)) (capp (cren xi f) (cren xi x)).
Proof.
  intros m s; destruct (eval_rd_ren m) as (_ & _ & _ & H & _); apply H; [apply req_refl | intros s'; apply req_refl].
Qed.

(** * The eliminations *)

Lemma gtie_app Gamma T T1 T2 u b c x : wf_ty [] (T1 :: Gamma) T2 -> has_ty [] Gamma b T1 -> ty_eq [] Gamma T (TPi T1 T2) ->
  creg c -> creg x -> gtie Gamma T u c -> gtie Gamma T1 b x -> gtie Gamma (ty_subst1 b T2) (app u b) (capp c x).
Proof.
  intros HB Hb EX Rc Rx Hu Hx tau xi Delta Hxi HD.
  pose proof (cereg_cenv_ctx Delta (fun k => k)) as Gr.
  pose proof (cper_at_env_conv _ _ _ _ _ (ty_eq_later _ _ _ _ _ _ Hxi HD EX) (Hu tau xi Delta Hxi HD)) as Pf.
  cbn [ty_dsubst ty_ren] in Pf.
  pose proof (has_ty_later _ _ _ _ _ _ Hxi HD Hb) as Hb'.
  assert (HB' : wf_ty [] (ty_ren xi (ty_dsubst tau T1) :: Delta) (ty_ren (up_ren xi) (ty_dsubst tau T2))).
  { refine (wf_ty_ren _ _ _ _ _ (ren_ok_up _ _ _ _ Hxi) (C_cons _ _ _ HD (has_ty_wf_ty _ _ _ _ Hb')) (wf_ty_dsubst tau _ _ HB)). }
  pose proof (cper_env_app _ _ _ _ _ _ _ HB' Hb' Pf (Hx tau xi Delta Hxi HD)) as P.
  rewrite ty_dsubst_subst1, ty_ren_subst1; cbn [tm_dsubst tm_ren].
  refine (cper_ext _ _ _ _ _ _ _ Gr (comp_eq_refl _) _ (creg_eval _ _ _ Gr)
    (creg_ren _ _ (creg_shift _ _ (creg_app _ _ Rc Rx))) P).
  exact (comp_eq_sym _ _ (comp_eq_trans _ _ _ (comp_eq_ren _ _ _ (comp_eq_shift_app _ _ _ Rx)) (comp_eq_ren_app _ _ _))).
Qed.

Lemma gtie_fst Gamma T T1 T2 u c : ty_eq [] Gamma T (TSigma T1 T2) -> creg c -> gtie Gamma T u c -> gtie Gamma T1 (fst u) (cfst c).
Proof.
  intros EX Rc Hu tau xi Delta Hxi HD.
  pose proof (cereg_cenv_ctx Delta (fun k => k)) as Gr.
  pose proof (cper_at_env_conv _ _ _ _ _ (ty_eq_later _ _ _ _ _ _ Hxi HD EX) (Hu tau xi Delta Hxi HD)) as Pf.
  cbn [ty_dsubst ty_ren] in Pf.
  pose proof (creg_ren xi _ (creg_shift tau _ Rc)) as Rs.
  refine (cper_ext _ _ _ _ _ _ _ Gr (comp_eq_refl _) _ (creg_eval _ _ _ Gr) (creg_ren _ _ (creg_shift _ _ (creg_fst _ Rc)))
    (cper_env_fst _ _ _ _ _ Rs Pf)).
  exact (comp_eq_sym _ _ (comp_eq_trans _ _ _ (comp_eq_ren _ _ _ (comp_eq_shift_fst _ _)) (comp_eq_ren_fst _ _))).
Qed.

Lemma gtie_snd Gamma T T1 T2 u c : wf_ty [] (T1 :: Gamma) T2 -> has_ty [] Gamma (fst u) T1 -> ty_eq [] Gamma T (TSigma T1 T2) ->
  creg c -> gtie Gamma T u c -> gtie Gamma (ty_subst1 (fst u) T2) (snd u) (csnd c).
Proof.
  intros HB Hf EX Rc Hu tau xi Delta Hxi HD.
  pose proof (cereg_cenv_ctx Delta (fun k => k)) as Gr.
  pose proof (cper_at_env_conv _ _ _ _ _ (ty_eq_later _ _ _ _ _ _ Hxi HD EX) (Hu tau xi Delta Hxi HD)) as Pf.
  cbn [ty_dsubst ty_ren] in Pf.
  pose proof (creg_ren xi _ (creg_shift tau _ Rc)) as Rs.
  pose proof (has_ty_later _ _ _ _ _ _ Hxi HD Hf) as Hf'; cbn [tm_dsubst tm_ren] in Hf'.
  assert (HB' : wf_ty [] (ty_ren xi (ty_dsubst tau T1) :: Delta) (ty_ren (up_ren xi) (ty_dsubst tau T2))).
  { refine (wf_ty_ren _ _ _ _ _ (ren_ok_up _ _ _ _ Hxi) (C_cons _ _ _ HD (has_ty_wf_ty _ _ _ _ Hf')) (wf_ty_dsubst tau _ _ HB)). }
  rewrite ty_dsubst_subst1, ty_ren_subst1; cbn [tm_dsubst tm_ren].
  refine (cper_ext _ _ _ _ _ _ _ Gr (comp_eq_refl _) _ (creg_eval _ _ _ Gr) (creg_ren _ _ (creg_shift _ _ (creg_snd _ Rc)))
    (cper_env_snd _ _ _ _ _ Rs HB' Hf' Pf)).
  exact (comp_eq_sym _ _ (comp_eq_trans _ _ _ (comp_eq_ren _ _ _ (comp_eq_shift_snd _ _ Rc)) (comp_eq_ren_snd _ _))).
Qed.

Lemma gtie_papp Gamma T T1 t0 t1 u c r : ty_eq [] Gamma T (TPath T1 t0 t1) -> creg c -> gtie Gamma T u c ->
  gtie Gamma (ty_dsubst1 r T1) (papp u r) (cpapp c r).
Proof.
  intros EX Rc Hu tau xi Delta Hxi HD.
  pose proof (cereg_cenv_ctx Delta (fun k => k)) as Gr.
  pose proof (cper_at_env_conv _ _ _ _ _ (ty_eq_later _ _ _ _ _ _ Hxi HD EX) (Hu tau xi Delta Hxi HD)) as Pf.
  cbn [ty_dsubst ty_ren] in Pf.
  rewrite ty_dsubst_dsubst1, ty_ren_dsubst1; cbn [tm_dsubst tm_ren].
  refine (cper_ext _ _ _ _ _ _ _ Gr (comp_eq_refl _) _ (creg_eval _ _ _ Gr) (creg_ren _ _ (creg_shift _ _ (creg_papp _ _ Rc)))
    (cper_env_papp _ _ _ _ _ _ _ Pf)).
  exact (comp_eq_sym _ _ (comp_eq_trans _ _ _ (comp_eq_ren _ _ _ (comp_eq_shift_papp _ _ _)) (comp_eq_ren_papp _ _ _))).
Qed.

(** * The variable *)

Lemma nterm_var k : nterm (var k).
Proof. split; [intros [He | He]; discriminate | intros [He | (r & He)]; discriminate]. Qed.

(** A variable under its context's environment is related to its reflection
    at any closure its type is related to. *)
Lemma cper_env_var Delta m B A rho delta l R : in_ctx Delta m B -> cereg rho ->
  teq l B (cenv_id Delta) dvar A rho delta R ->
  cper B (cenv_id Delta) dvar (ceval (var m) (cenv_id Delta) dvar) (creflect A rho delta (var m)).
Proof.
  intros Hm Gr D.
  pose proof (cereg_cenv_ctx Delta (fun k => k)) as GD.
  destruct (cenv_ctx_lookup _ _ _ Hm (fun j => j)) as (B0 & w & -> & Ec).
  assert (Gw : cereg (fun k => cenv_id Delta (w k))) by (intros k; apply GD).
  pose proof (proj1 (teq_sim_lvl _ _ _ _ _ _ _ _ D GD Gr) false _ _ _ _ _ _ Gw Gr
    (cclo_sim_ren_r _ _ _ _) (cclo_sim_refl _ _ _)) as D2.
  apply (proj2 (cper_ty_ren _ _ _ _ _ _ GD)).
  refine (cper_l_ccof _ _ _ _ _ _ Gw (creg_eval _ _ _ GD) (ccof_sym _ _ (ccof_var _ _ _ GD)) _).
  apply (proj2 (cper_iff _ _ _ _ _ _ _ _ _ _ Gw Gr D2)); rewrite Ec.
  exact (creflect_rel_lvl _ _ _ _ _ _ _ _ _ Gw Gr (nterm_var m) D2).
Qed.

(** * Examples *)

(** A term related to a computation at the identity is so at a weakening. *)
Example gtie_weaken Gamma A T u c : creg c -> gtie Gamma T u c -> ren_ok S Gamma (A :: Gamma) ->
  gtie (A :: Gamma) (ty_ren S T) (tm_ren S u) (cren S c).
Proof.
  intros Rc H Hs.
  assert (Hi : ren_ok S (dctx dvar Gamma) (A :: Gamma)) by (rewrite dctx_id; exact Hs).
  pose proof (gtie_later dvar S _ _ _ _ _ Hi Rc H) as G.
  rewrite ty_dsubst_id, tm_dsubst_id in G.
  intros tau xi Delta Hxi HD; pose proof (G tau xi Delta Hxi HD) as P.
  pose proof (cereg_cenv_ctx Delta (fun k => k)) as Gr.
  refine (cper_ext _ _ _ _ _ _ _ Gr (comp_eq_refl _) _ (creg_eval _ _ _ Gr)
    (creg_ren _ _ (creg_shift _ _ (creg_ren _ _ Rc))) P).
  apply comp_eq_ren, comp_eq_shift, comp_eq_ren, comp_eq_shift_dvar, Rc.
Qed.
