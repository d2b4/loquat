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
    CartesianUniverses.NbeSemPath, CartesianUniverses.NbeSimLevels,
    CartesianUniverses.Presupposition, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export GluingTie.
From Loquat.CartesianUniverses Require Import EvalRen NfOfNbe NbeNeApp NbePerLeft NbeRenLaws NbeSemComplete NbeSemPath NbeSimLevels Presupposition.
Import ListNotations.

(** * The eliminations at a context's environment *)

(** A family under the argument's reading is its instance at the argument. *)
Lemma cper_env_family Gamma T1 T2 b c c' : wf_ty [] (T1 :: Gamma) T2 -> has_ty [] Gamma b T1 ->
  cper T2 (ccons (ceval b (cenv_id Gamma) dvar) (cenv_id Gamma)) dvar c c' ->
  cper (ty_subst1 b T2) (cenv_id Gamma) dvar c c'.
Proof.
  intros HB Hb P.
  pose proof (cereg_cenv_ctx Gamma (fun k => k)) as Gr.
  pose proof (csem_of_has _ _ _ Hb) as Sb.
  pose proof (csub_per_env _ (csem_ctx_csctx _ _ _ (proj1 (proj1 Sb)) (Instances.sat_nil dvar))) as E.
  destruct (csem_family_at _ _ _ _ _ _ _ _ _ _ (csem_of_wf _ _ HB) Sb (Instances.sat_nil dvar) Gr Gr E) as (l & D).
  assert (Eu : ty_subst (up var) T2 = T2).
  { transitivity (ty_subst var T2); [apply ty_subst_ext; intros [| k]; reflexivity | apply ty_subst_id]. }
  rewrite tm_subst_id, ty_subst_id, Eu in D.
  exact (proj1 (cper_teq _ _ _ _ _ _ _ _ _ (cereg_ccons _ _ (creg_eval _ _ _ Gr) Gr) Gr D) P).
Qed.

Lemma cper_env_app Gamma T1 T2 u b c x : wf_ty [] (T1 :: Gamma) T2 -> has_ty [] Gamma b T1 ->
  cper (TPi T1 T2) (cenv_id Gamma) dvar (ceval u (cenv_id Gamma) dvar) c ->
  cper T1 (cenv_id Gamma) dvar (ceval b (cenv_id Gamma) dvar) x ->
  cper (ty_subst1 b T2) (cenv_id Gamma) dvar (ceval (app u b) (cenv_id Gamma) dvar) (capp c x).
Proof.
  intros HB Hb Pf Pa.
  pose proof (cereg_cenv_ctx Gamma (fun k => k)) as Gr.
  apply (cper_env_family _ _ _ _ _ _ HB Hb).
  exact (cper_l_ccof _ _ _ _ _ _ (cereg_ccons _ _ (creg_eval _ _ _ Gr) Gr) (creg_eval _ _ _ Gr)
    (ccof_sym _ _ (ccof_eval_app _ _ _ _ Gr)) (cper_pi_app _ _ _ _ _ _ _ _ Gr Pf Pa)).
Qed.

Lemma cper_env_fst Gamma T1 T2 u c : creg c ->
  cper (TSigma T1 T2) (cenv_id Gamma) dvar (ceval u (cenv_id Gamma) dvar) c ->
  cper T1 (cenv_id Gamma) dvar (ceval (fst u) (cenv_id Gamma) dvar) (cfst c).
Proof.
  intros Rc P.
  pose proof (cereg_cenv_ctx Gamma (fun k => k)) as Gr.
  exact (cper_sigma_fst _ _ _ _ _ _ _ _ Gr (creg_eval _ _ _ Gr) (creg_fst _ Rc)
    (ccof_sym _ _ (ccof_eval_fst _ _ _ Gr)) (ccof_refl _) P).
Qed.

Lemma cper_env_snd Gamma T1 T2 u c : creg c -> wf_ty [] (T1 :: Gamma) T2 -> has_ty [] Gamma (fst u) T1 ->
  cper (TSigma T1 T2) (cenv_id Gamma) dvar (ceval u (cenv_id Gamma) dvar) c ->
  cper (ty_subst1 (fst u) T2) (cenv_id Gamma) dvar (ceval (snd u) (cenv_id Gamma) dvar) (csnd c).
Proof.
  intros Rc HB Hf P.
  pose proof (cereg_cenv_ctx Gamma (fun k => k)) as Gr.
  apply (cper_env_family _ _ _ _ _ _ HB Hf).
  exact (cper_sigma_snd _ _ _ _ _ _ _ _ _ Gr (creg_eval _ _ _ Gr) (creg_snd _ Rc) (creg_eval _ _ _ Gr)
    (ccof_sym _ _ (ccof_eval_fst _ _ _ Gr)) (ccof_sym _ _ (ccof_eval_snd _ _ _ Gr)) (ccof_refl _) P).
Qed.

Lemma cper_env_papp Gamma T1 t0 t1 u c r :
  cper (TPath T1 t0 t1) (cenv_id Gamma) dvar (ceval u (cenv_id Gamma) dvar) c ->
  cper (ty_dsubst1 r T1) (cenv_id Gamma) dvar (ceval (papp u r) (cenv_id Gamma) dvar) (cpapp c r).
Proof.
  intros P.
  pose proof (cereg_cenv_ctx Gamma (fun k => k)) as Gr.
  apply (proj2 (cper_ty_dsubst_seq _ _ _ _ _ _ _ Gr (dcomp_id_l _))).
  pose proof (cper_path_at _ _ _ _ _ _ _ r Gr P) as Q.
  refine (cper_l_ccof _ _ _ _ _ _ (cereg_cenv_ctx Gamma (fun k => k)) (creg_eval _ _ _ Gr) _ Q).
  pose proof (ccof_eval_papp u r (cenv_id Gamma) dvar Gr) as Ce; rewrite dsubst_id in Ce; exact (ccof_sym _ _ Ce).
Qed.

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

(** At a later stage, as a clause reads a path's line. *)
Lemma gtie_papp_at sigma r Gamma T T1 t0 t1 u c : ty_eq [] Gamma T (TPath T1 t0 t1) -> creg c -> gtie Gamma T u c ->
  gtie (dctx sigma Gamma) (ty_dsubst (dscons r sigma) T1) (papp (tm_dsubst sigma u) r) (cpapp (comp_shift sigma c) r).
Proof.
  intros EX Rc Hu.
  pose proof (ty_eq_dsubst sigma _ _ _ EX) as EXs; cbn [ty_dsubst] in EXs.
  pose proof (gtie_papp _ _ _ _ _ _ _ r EXs (creg_shift _ _ Rc) (gtie_dsubst sigma _ _ _ _ Rc Hu)) as P.
  unfold ty_dsubst1 in P; rewrite ty_dsubst_comp in P.
  rewrite (ty_dsubst_ext T1 _ (dscons r sigma)) in P; [exact P |].
  intros [| n]; [reflexivity |]; cbn; unfold dup; cbn; rewrite dsubst_comp; apply dsubst_id.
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

Lemma comp_eq_shift_reflect s A rho delta e : cereg rho ->
  comp_eq (comp_shift s (creflect A rho delta e)) (creflect A (cenv_shift s rho) (dcomp s delta) (tm_dsubst s e)).
Proof.
  intros G m sigma; unfold comp_shift, creflect, vreflect, vshift; cbn.
  rewrite tm_dsubst_comp; apply req_reflect;
    [intros k t; exact (ceenv_sym _ _ (ceenv_shift_comp sigma s rho G) k m t) | apply dcomp_assoc].
Qed.

Lemma comp_eq_ren_reflect xi A rho delta e :
  comp_eq (cren xi (creflect A rho delta e)) (creflect A (cenv_ren xi rho) delta (tm_ren xi e)).
Proof.
  intros m s; unfold cren, creflect, vreflect, vren; cbn.
  destruct (eval_rd_ren m) as (_ & _ & _ & _ & _ & _ & _ & H & _).
  rewrite tm_dsubst_ren; apply H; [intros k s'; apply req_refl | apply seq_refl].
Qed.

(** A variable is related to its reflection at any closure its type is related
    to, at every later stage and renaming. *)
Lemma gtie_var Gamma m B A rho delta : cereg rho -> in_ctx Gamma m B -> gty_rel Gamma B A rho delta ->
  gtie Gamma B (var m) (creflect A rho delta (var m)).
Proof.
  intros Gr Hm Ht tau xi Delta Hxi HD.
  destruct (Ht tau xi Delta Hxi HD) as (l & R & D).
  pose proof (cereg_ren xi _ (cereg_shift tau _ Gr)) as Gx.
  pose proof (cper_env_var _ _ _ _ _ _ l R (Hxi _ _ (in_ctx_dsubst tau _ _ _ Hm)) Gx D) as P.
  refine (cper_r_eq _ _ _ _ _ _ (cereg_cenv_ctx Delta (fun k => k)) _ _ P).
  - exact (creg_ren _ _ (creg_shift _ _ (creg_reflect _ _ _ _ Gr))).
  - refine (comp_eq_sym _ _ (comp_eq_trans _ _ _ (comp_eq_ren _ _ _ (comp_eq_shift_reflect _ _ _ _ _ Gr)) _)).
    exact (comp_eq_ren_reflect _ _ _ _ _).
Qed.

(** The variable of a family's binder. *)
Lemma gtie_var0 Gamma T A rho delta : cereg rho -> gty_rel Gamma T A rho delta ->
  gtie (T :: Gamma) (ty_ren S T) (var 0) (creflect A (cenv_ren S rho) delta (var 0)).
Proof.
  intros Gr Ht.
  exact (gtie_var _ _ _ _ _ _ (cereg_ren _ _ Gr) (in_here _ _) (gty_rel_ren _ _ _ _ _ _ _ Gr (ren_ok_shift _ _) Ht)).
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
