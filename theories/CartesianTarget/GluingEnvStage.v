(** The environment of a context at a later stage, for C5's relation of a term
    to a computation ([gtie], GluingTie.v): a relation at a later stage is
    at that stage's context, while a closure reads the context's environment
    shifted to that stage. Here those two environments are related
    ([cenv_per_stage]), and so a term's reading in one crosses to the other
    ([cper_stage_env]). Part (n5d2) of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's GluingEnvStage.v
    (CartesianUniverses). Departure: a variable's neutrality is
    NbeSemNatrecNe.v's [nterm_var], and the stage hypotheses are NbeSat.v's
    [csat].

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export GluingTieLaws.
From Loquat.CartesianTarget Require Import NbeKanLeftSubst NbeSemNatrecNe NbeSemComplete NbeSimLevels NbePerLeft Presupposition.
Import ListNotations.

(** * The environment of a context at a later stage *)

Theorem cenv_per_stage s Gamma : wf_ctx [] Gamma -> forall xi,
  cenv_per (dctx s Gamma) dvar (cenv_ctx (dctx s Gamma) xi) (cenv_shift s (cenv_ctx Gamma xi)).
Proof.
  induction Gamma as [| A Gamma IH]; intros HG xi; [exact I |].
  inversion HG as [| ? ? ? HG' HA]; subst.
  set (rho := cenv_ctx (dctx s Gamma) (fun k => xi (S k))).
  set (rho' := cenv_shift s (cenv_ctx Gamma (fun k => xi (S k)))).
  assert (Gr : cereg rho) by apply cereg_cenv_ctx.
  assert (Gr' : cereg rho') by exact (cereg_shift _ _ (cereg_cenv_ctx _ _)).
  pose proof (IH HG' (fun k => xi (S k))) as E.
  split; [exact E |].
  change (cper (ty_dsubst s A) rho dvar (creflect (ty_dsubst s A) rho dvar (var (xi 0)))
    (comp_shift s (creflect A (cenv_ctx Gamma (fun k => xi (S k))) dvar (var (xi 0))))).
  destruct (csem_of_wf _ _ (wf_ty_dsubst s _ _ HA)) as (_ & l & Hl).
  assert (Ec : csub_per (dctx s Gamma) dvar var rho var rho')
    by exact (csub_per_cenv _ _ _ _ Gr Gr' (fun k => k) E).
  destruct (Hl _ _ _ _ _ (csat_nil dvar) Gr Gr' Ec) as (R & D); rewrite !ty_subst_id in D.
  assert (D1 : teq l (ty_dsubst s A) rho dvar A rho' (dcomp dvar s) R)
    by exact (proj1 (teq_sim_lvl _ _ _ _ _ _ _ _ D Gr Gr') false _ _ _ _ _ _ Gr Gr'
                (cclo_sim_refl _ _ _) (cclo_sim_dsubst_r _ _ _ _)).
  pose proof (proj2 (cper_iff _ _ _ _ _ _ _ _ _ _ Gr Gr' D1) (creflect_rel_lvl _ _ _ _ _ _ _ _ (var (xi 0)) Gr Gr' (nterm_var _) D1)) as P.
  refine (cper_r_eq _ _ _ _ _ _ Gr (creg_shift _ _ (cereg_cenv_ctx (A :: Gamma) xi 0)) _ P).
  eapply comp_eq_trans; [| exact (comp_eq_sym _ _ (comp_eq_shift_reflect s A _ dvar (var (xi 0)) (cereg_cenv_ctx _ _)))].
  intros m t; unfold creflect, vreflect; apply req_reflect;
    [intros k u; apply req_refl | apply dcomp_seq; [apply seq_refl | exact (seq_trans _ _ _ (dcomp_id_l _) (seq_sym _ _ (dcomp_id_r _)))]].
Qed.

(** A term of a context at a later stage reads alike in that stage's
    environment and in the context's shifted; so does a type. *)
Lemma cteq_env_stage s Delta Y : wf_ctx [] Delta -> wf_ty [] (dctx s Delta) Y ->
  exists l, cteq l Y (cenv_id (dctx s Delta)) dvar Y (cenv_shift s (cenv_id Delta)) dvar.
Proof.
  intros HD HY; pose proof (cereg_cenv_ctx (dctx s Delta) (fun k => k)) as Gr.
  pose proof (cereg_shift s _ (cereg_cenv_ctx Delta (fun k => k))) as Gr'.
  destruct (csem_of_wf _ _ HY) as (_ & l & Hl).
  pose proof (Hl _ _ _ _ _ (csat_nil dvar) Gr Gr' (csub_per_cenv _ _ _ _ Gr Gr' (fun k => k) (cenv_per_stage s _ HD _))) as D.
  rewrite !ty_subst_id in D; exists l; exact D.
Qed.

Lemma cper_env_stage s Delta t Y : wf_ctx [] Delta -> has_ty [] (dctx s Delta) t Y ->
  cper Y (cenv_id (dctx s Delta)) dvar (ceval t (cenv_id (dctx s Delta)) dvar)
    (ceval t (cenv_shift s (cenv_id Delta)) dvar).
Proof.
  intros HD Ht; pose proof (cereg_cenv_ctx (dctx s Delta) (fun k => k)) as Gr.
  pose proof (cereg_shift s _ (cereg_cenv_ctx Delta (fun k => k))) as Gr'.
  pose proof (proj2 (csem_of_has _ _ _ Ht) _ _ _ _ _ (csat_nil dvar) Gr Gr'
    (csub_per_cenv _ _ _ _ Gr Gr' (fun k => k) (cenv_per_stage s _ HD _))) as P.
  rewrite ty_subst_id, !tm_subst_id in P; exact P.
Qed.

(** The relation at a type of a later stage moves from that stage's environment to the context's shifted. *)
Lemma cper_type_stage s Delta Y c c' : wf_ctx [] Delta -> wf_ty [] (dctx s Delta) Y ->
  cper Y (cenv_id (dctx s Delta)) dvar c c' -> cper Y (cenv_shift s (cenv_id Delta)) dvar c c'.
Proof.
  intros HD HY P.
  pose proof (cereg_cenv_ctx (dctx s Delta) (fun k => k)) as Gr.
  pose proof (cereg_shift s _ (cereg_cenv_ctx Delta (fun k => k))) as Gx.
  destruct (cteq_env_stage s Delta _ HD HY) as (l & R & D).
  exact (proj2 (cper_iff _ _ _ _ _ _ _ _ _ _ Gx Gr (proj1 (teq_sym_lvl _ _ _ _ _ _ _ _ D (cereg_mono _ Gr) (cereg_mono _ Gx))))
    (proj1 (cper_iff _ _ _ _ _ _ _ _ _ _ Gr Gx D) P)).
Qed.

(** A term's reading under a stage [ζ] into a later context, from the relation in that context's environment. *)
Lemma cper_stage_env_at sigma zeta Delta Y t g : wf_ctx [] Delta ->
  has_ty [] (dctx sigma Delta) (tm_dsubst zeta t) (ty_dsubst zeta Y) ->
  cper (ty_dsubst zeta Y) (cenv_id (dctx sigma Delta)) dvar (ceval (tm_dsubst zeta t) (cenv_id (dctx sigma Delta)) dvar) g ->
  cper Y (cenv_shift sigma (cenv_id Delta)) (dcomp dvar zeta) (ceval t (cenv_shift sigma (cenv_id Delta)) (dcomp dvar zeta)) g.
Proof.
  intros HD Ht P.
  pose proof (cereg_cenv_ctx (dctx sigma Delta) (fun k => k)) as Gr.
  pose proof (cereg_shift sigma _ (cereg_cenv_ctx Delta (fun k => k))) as Gx.
  pose proof (cper_trans _ _ _ _ _ _ Gr (cper_sym _ _ _ _ _ Gr (cper_env_stage _ _ _ _ HD Ht)) P) as P1.
  pose proof (cper_type_stage _ _ _ _ _ HD (has_ty_wf_ty _ _ _ _ Ht) P1) as P2.
  pose proof (proj1 (cper_ty_dsubst _ _ _ _ _ _ Gx) P2) as P3.
  assert (RE : creg (ceval t (cenv_shift sigma (cenv_id Delta)) (dcomp dvar zeta))) by exact (creg_eval _ _ _ Gx).
  pose proof (proj2 (cper_reg _ _ _ _ _ P3)) as Rg.
  exact (cper_csim_r _ _ _ _ _ _ _ Gx RE Rg (csim_dsubst_at zeta t _ dvar) (csim_refl g) P3).
Qed.

(** A term's reading at a later stage, from the relation in that stage's environment. *)
Lemma cper_stage_env sigma Delta Y t g : wf_ctx [] Delta ->
  has_ty [] (dctx sigma Delta) (tm_dsubst sigma t) (ty_dsubst sigma Y) ->
  cper (ty_dsubst sigma Y) (cenv_id (dctx sigma Delta)) dvar (ceval (tm_dsubst sigma t) (cenv_id (dctx sigma Delta)) dvar) g ->
  cper Y (cenv_shift sigma (cenv_id Delta)) (dcomp sigma dvar) (ceval t (cenv_shift sigma (cenv_id Delta)) (dcomp sigma dvar)) g.
Proof.
  intros HD Ht P.
  pose proof (cereg_shift sigma _ (cereg_cenv_ctx Delta (fun k => k))) as Gx.
  assert (Sd : seq (dcomp dvar sigma) (dcomp sigma dvar))
    by exact (seq_trans _ _ _ (dcomp_id_l _) (seq_sym _ _ (dcomp_id_r _))).
  pose proof (cper_eenv _ _ _ _ _ _ _ Gx Gx (ceenv_refl _) Sd (cper_stage_env_at _ _ _ _ _ _ HD Ht P)) as P5a.
  exact (cper_l_eq _ _ _ _ _ _ Gx (creg_eval _ _ _ Gx) (comp_eq_eval t _ _ _ _ (ceenv_refl _) Sd) P5a).
Qed.

(** * Examples *)

(** A closed type reads alike in both environments of the empty context. *)
Example cteq_env_stage_bool s :
  exists l, cteq l TBool (cenv_id (dctx s [])) dvar TBool (cenv_shift s (cenv_id [])) dvar.
Proof. exact (cteq_env_stage s [] TBool (C_nil _) (W_bool _ _ (C_nil _))). Qed.
