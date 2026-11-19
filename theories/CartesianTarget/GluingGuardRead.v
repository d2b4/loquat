(** The guarded glued substitution of C5 (GluingGuard.v) that a glued
    substitution whose head, at an identity type, reads a pair gives:
    at the stage's instance of the context and cofibrations
    (GluingStageCtx.v's [genv_dctx]), the tail extended by the pair's
    path, glued at the instance of the path type, guarded by the read
    cofibration at the constant path ([ggenv_read]), by
    GluingGuardCons.v's [ggenv_cons]: in the model, the read path is
    constant where the read cofibration holds (NbeIdPairRead.v's
    [cper_idpath_const]), and in the terms, the pair's path equals the
    constant path under a cofibration that the read one entails. With
    GluingIdJHead.v's [gid_head], the head reads such a pair or a
    neutral ([gid_head_guard]). [idJ] at a pair is glued there, by
    GluingGuardIdJUnder.v's [ggsem_idJ_under]. Part (n5d5e4c4c2a) of
    C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's NbeSemIdJRead.v
    ([cguard_read]), restated over glued substitutions.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import GluingStageCtx GluingGuardCons GluingIdJHead GluingReflectId
  NbeIdPairRead NbeIdPart NbeSemIdJRead NbeKanLeftSubst GluingWeaken GluingSumrecHead Presupposition GluingIdPart.
Import ListNotations.

Section Read.

Variables (phi : list cof) (Gamma : list ty) (A : ty) (a0 a1 : tm) (Delta : list ty)
  (tau : nat -> tm) (rho : cenv) (delta : stage) (u : tm) (X : comp).
Hypothesis Hg : genv phi (TId A a0 a1 :: Gamma) Delta (scons u tau) (ccons X rho) delta.

Local Notation PA := (TPath (ty_dshift A) a0 a1).
Local Notation A' := (ty_subst tau (ty_dsubst delta A)).
Local Notation a0' := (tm_subst tau (tm_dsubst delta a0)).
Local Notation a1' := (tm_subst tau (tm_dsubst delta a1)).

(** The tail extended by the read pair's path, at the stage's instance
    of the context, guarded by the read cofibration. *)
Theorem ggenv_read cf cf' p l : cidp X cf' -> entails [cf'] cf ->
  tm_eq [] Delta u (idpair cf p) (TId A' a0' a1') ->
  tm_eq [cf] Delta p (plam (tm_dshift a0')) (TPath (ty_dshift A') a0' a1') ->
  gl l PA rho delta Delta (TPath (ty_dshift A') a0' a1') p (cidpath X) ->
  ggenv (map (csubst delta) phi) (dctx delta Gamma) (ty_dsubst delta PA) cf'
    (tm_dsubst delta (plam (tm_dshift a0))) Delta (scons p tau) (ccons (cidpath X) rho) dvar.
Proof.
  intros Hx F Eu Ep Gp.
  pose proof (genv_tail _ _ _ _ _ _ _ Hg) as Hg1.
  change (stl (scons u tau)) with tau in Hg1; change (fun k => ccons X rho (S k)) with rho in Hg1.
  pose proof Hg1 as (Hs & HG & HD & Gr & Hp & _).
  pose proof Hg as (_ & HG0 & _ & Gx & _).
  inversion HG0 as [| ? ? ? _ WI]; subst.
  destruct (wf_id_inv _ _ _ _ _ WI) as (WA & T0 & T1).
  assert (WP : wf_ty phi Gamma PA).
  { apply W_path; [exact (wf_ty_dshift _ _ _ WA) | rewrite ty_dsubst1_shift; exact T0 |
      rewrite ty_dsubst1_shift; exact T1]. }
  pose proof (proj1 (cper_ty_ren _ _ _ _ _ _ Gx) (genv_cper _ _ _ _ _ _ _ _ (in_here _ _) Hg)) as PX.
  change (ccons X rho 0) with X in PX.
  pose proof (proj1 (cper_reg _ _ _ _ _ PX)) as RX.
  destruct (cper_id_path _ _ _ _ _ _ _ _ Gr PX Hx) as (_ & PP).
  destruct (genv_head _ _ _ _ _ _ _ _ _ Hg) as (Hy & _); cbn [ty_dsubst ty_subst] in Hy.
  pose proof (genv_wf_ty _ _ _ _ _ _ Hg1 _ WI) as WI'; cbn [ty_dsubst ty_subst] in WI'.
  pose proof (gtie_idpath _ _ _ _ _ _ _ _ _ (TE_refl _ _ _ WI') Eu RX Hy) as Ty.
  destruct (genv_cteq _ _ _ _ _ _ _ _ (TE_refl _ _ _ WP) Hg1) as (k & C).
  pose proof (gl_dctx _ _ _ _ _ _ _ _ _ Gr C PP Gp) as Gp'.
  apply (ggenv_cons _ _ _ _ _ _ _ _ _ _ _ (max l k) (genv_dctx _ _ _ _ _ _ Hg1)).
  - exact (proj1 (proj2 judg_dsubst) _ _ _ WP delta).
  - exact (proj2 (cper_ty_dsubst_seq _ _ _ _ _ _ _ Gr (dcomp_id_l delta)) PP).
  - rewrite ty_dsubst_id, ty_dsubst_tpath_shift, ty_subst_tpath_shift; exact Ty.
  - rewrite ty_dsubst_id.
    replace (ty_subst tau (ty_dsubst delta PA)) with (TPath (ty_dshift A') a0' a1')
      by (rewrite ty_dsubst_tpath_shift, ty_subst_tpath_shift; reflexivity).
    exact Gp'.
  - intros s Hs1.
    assert (Gs : cereg (cenv_shift s rho)) by apply cereg_shift, Gr.
    assert (Q : seq (dcomp (dcomp s dvar) delta) (dcomp s delta)) by (intros n; reflexivity).
    apply (proj2 (cper_ty_dsubst_seq _ _ _ _ _ _ _ Gs Q)).
    refine (cper_r_sim _ _ _ _ _ _ Gs (creg_eval _ _ _ Gs) (csim_dsubst_at _ _ _ _) _).
    refine (cper_r_eq _ _ _ _ _ _ Gs (creg_eval _ _ _ Gs)
      (comp_eq_eval _ _ _ _ _ (ceenv_refl _) (seq_sym _ _ Q)) _).
    exact (cper_idpath_const _ _ _ _ _ _ cf' Gr PX Hx s (Hs1 cf' (or_introl eq_refl))).
  - rewrite csubst_id, tm_dsubst_id, ty_dsubst_id, tm_dsubst_plam_const, tm_subst_plam_const,
      ty_dsubst_tpath_shift, ty_subst_tpath_shift.
    assert (Lc : cof_le [cf'] [cf]) by (intros c [<- | []]; exact F).
    exact (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _ Ep _ Lc).
Qed.

(** The head's reading at the identity type (GluingIdJHead.v's
    [gid_head]): a pair, the head equal to it, with the guarded glued
    substitution consing its path, or a neutral. *)
Corollary gid_head_guard : gsem_ty phi Gamma A -> gsem_tm phi Gamma a0 A -> gsem_tm phi Gamma a1 A ->
  (exists cf cf' p, cidp X cf' /\ entails [cf] cf' /\ entails [cf'] cf /\
     tm_eq [] Delta u (idpair cf p) (TId A' a0' a1') /\
     ggenv (map (csubst delta) phi) (dctx delta Gamma) (ty_dsubst delta PA) cf'
       (tm_dsubst delta (plam (tm_dshift a0))) Delta (scons p tau) (ccons (cidpath X) rho) dvar) \/
  (exists e, cneut_id X e /\ ne_of Delta u e (TId A' a0' a1')).
Proof.
  intros IA I0 I1.
  destruct (gid_head _ _ _ _ _ _ _ _ _ _ _ IA I0 I1 Hg)
    as [(cf & cf' & p & l & Hx & F1 & F2 & Eu & Ep & Gp) | N]; [left | right; exact N].
  exists cf, cf', p; split; [exact Hx | split; [exact F1 | split; [exact F2 | split; [exact Eu |]]]].
  exact (ggenv_read cf cf' p l Hx F2 Eu Ep Gp).
Qed.

End Read.
