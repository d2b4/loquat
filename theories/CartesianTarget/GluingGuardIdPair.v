(** Pairs of identity types in the guarded gluing judgments of C5
    (GluingGuard.v), as GluingIdPairRule.v has them over every glued
    substitution ([ggsem_T_idpair]). The identity type's parts come from
    GluingGuardId.v's formation; the path is judged only at the guarded
    substitutions, and its instance's typing comes from its guarded
    gluing judgment; the path's equation under the pair's cofibration is
    asked at each guarded substitution, in the terms under the
    cofibration's instance, as the guard's head equation ([ghead]) gives
    it when the path is the guarded variable. Part (n5d5e4c3d2) of C5's
    Norm (docs/plans/c5-norm.md).

    Source: Written here, following C5's GluingIdPairRule.v
    ([gsem_T_idpair]), restated over guarded substitutions.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export GluingGuardId.
From Loquat.CartesianTarget Require Import GluingSumRules GluingWeaken NbeIdJPair.
Import ListNotations.

(** * Pairs *)

Section Pair.

Variables (phi : list cof) (Gamma : list ty) (P : ty) (c : cof) (k : tm) (A : ty) (a0 a1 : tm).

Local Notation PA := (TPath (ty_dshift A) a0 a1).

(** The rule of pairs: a path constant under the cofibration, at every
    guarded glued substitution, makes a pair. *)
Theorem ggsem_T_idpair a p : wf_ty phi (P :: Gamma) A ->
  (forall zeta, cgsem_ty_eq (map (csubst zeta) phi) (dctx zeta Gamma) (ty_dsubst zeta P) (csubst zeta c)
     (tm_dsubst zeta k) (ty_dsubst zeta (TId A a0 a1)) (ty_dsubst zeta (TId A a0 a1))) ->
  (forall zeta, cgsem_ty_eq (map (csubst zeta) phi) (dctx zeta Gamma) (ty_dsubst zeta P) (csubst zeta c)
     (tm_dsubst zeta k) (ty_dsubst zeta PA) (ty_dsubst zeta PA)) ->
  cgsem_tm_eq phi Gamma P c k p p PA -> gsem_ty phi (P :: Gamma) A ->
  cgv_eq phi Gamma P c k a0 a0 A -> cgv_eq phi Gamma P c k a1 a1 A ->
  ggsem_tm phi Gamma P c k a0 A -> ggsem_tm phi Gamma P c k a1 A -> ggsem_tm phi Gamma P c k p PA ->
  (forall Delta tau rho delta, ggenv phi Gamma P c k Delta tau rho delta ->
     tm_eq [csubst delta a] Delta (tm_subst tau (tm_dsubst delta p))
       (tm_subst tau (tm_dsubst delta (plam (tm_dshift a0)))) (ty_subst tau (ty_dsubst delta PA))) ->
  ggsem_tm phi Gamma P c k (idpair a p) (TId A a0 a1).
Proof.
  intros WA HIz HPz Cp IA V0 V1 I0 I1 Ip Ep.
  assert (IP : ggsem_ty phi Gamma P c k PA).
  { apply (ggsem_W_path _ _ _ _ _ _ _ _ HPz).
    - exact (ggsem_ty_of _ _ _ _ _ _ (gsem_ty_dshift _ _ _ WA IA)).
    - intros b; rewrite ty_dsubst1_shift; destruct b; assumption.
    - intros b; rewrite ty_dsubst1_shift; destruct b; assumption. }
  destruct (ggid_at_intro _ _ _ _ _ _ _ _ WA HIz HPz IA V0 V1 I0 I1) as (l & H).
  apply (ggsem_tm_intro _ _ _ _ _ _ _ l); intros Delta tau rho delta Hg.
  destruct (H _ _ _ _ Hg) as (TA & TP & Hp & Hy & _).
  pose proof Hg as ((_ & _ & _ & Gr & _) & _).
  pose proof (creg_eval (idpair a p) _ delta Gr) as Rc.
  destruct (ggsem_tm_inst _ _ _ _ _ _ _ IP Ip _ _ _ _ Hg) as (lp & Gp).
  destruct (ggsem_tm_inst _ _ _ _ _ _ _ (ggsem_ty_of _ _ _ _ _ _ IA) I0 _ _ _ _ Hg) as (l0 & G0).
  destruct (ggsem_tm_inst _ _ _ _ _ _ _ (ggsem_ty_of _ _ _ _ _ _ IA) I1 _ _ _ _ Hg) as (l1 & G1).
  (* The pair's instance, typed from the instances of its parts. *)
  assert (HT' : wf_ty [] Delta (ty_subst tau (ty_dsubst delta (TId A a0 a1)))).
  { cbn [ty_dsubst ty_subst]; apply W_id; [exact (genv_wf_ty _ _ _ _ _ _ (proj1 Hg) _ WA) | |].
    - exact (gl_typed _ _ _ _ _ _ _ _ G0).
    - exact (gl_typed _ _ _ _ _ _ _ _ G1). }
  pose proof (Ep _ _ _ _ Hg) as Ep'.
  assert (Tl : has_ty [] Delta (tm_subst tau (tm_dsubst delta (idpair a p)))
    (ty_subst tau (ty_dsubst delta (TId A a0 a1)))).
  { pose proof (gl_typed _ _ _ _ _ _ _ _ Gp) as Tp0.
    cbn [ty_dsubst ty_subst tm_dsubst tm_subst] in HT', Ep', Tp0 |- *.
    rewrite ?ty_dsubst_up_shift, ?ty_subst_dshift in Ep', Tp0.
    rewrite tm_dsubst_up_shift, tm_subst_dshift in Ep'.
    exact (T_idpair _ _ _ _ _ _ _ HT' Tp0 Ep'). }
  pose proof (ggenv_cteq _ _ _ _ _ _ _ _ _ _ _ (cgsem_ty_dc_at _ _ _ _ _ _ HPz) Hg) as C.
  pose proof (ggenv_tm_cper _ _ _ _ _ _ _ _ _ _ _ _ Cp Hg) as Pp.
  pose proof (gout_ccof _ _ _ _ _ _ _ _ _ _ _ Gr (creg_idpath _ Rc)
    (ccof_sym _ _ (ccof_cidpath_idpair a p rho delta Gr)) TP C Pp (ex_intro _ lp Gp)) as Go.
  eexists; eexists; split; [exact (glu_id _ _ _ _ _ _ _ _ _ _ _ _ _ TA TP (gty_same_refl _) (gtm_same_refl _)) |].
  cbn [ty_dsubst ty_subst tm_dsubst tm_subst] in Tl, HT', Ep', Go |- *.
  rewrite ?ty_dsubst_up_shift, ?ty_subst_dshift, ?tm_dsubst_up_shift, ?tm_subst_dshift in Ep', Go.
  split; [exact (Logic.conj Rc (Logic.conj Tl Hy)) |].
  do 3 eexists; split; [exact (TE_refl _ _ _ HT') | split; [exact Hp |]].
  left; exists (csubst delta a), (csubst (dcomp dvar delta) a), (tm_subst tau (tm_dsubst delta p)).
  split; [exists 1; eexists; reflexivity |].
  rewrite (csubst_ext _ _ a (dcomp_id_l delta)).
  rewrite tm_dsubst_up_shift, tm_subst_dshift in Ep'.
  split; [exact (entails_head [] _) | split; [exact (entails_head [] _) |]].
  split; [exact (Typing.E_refl _ _ _ _ Tl) | split; [exact Ep' | exact Go]].
Qed.

End Pair.

(** * Examples *)

(** The pair of [⊤] and the path variable of [bool] from [true] to
    itself, guarded by [⊤] to the constant path, is judged at the
    identity type: its path is constant under [⊤] only where the guard
    holds. *)
Example ggsem_idpair_var : ggsem_tm [] [] (TPath TBool ttrue ttrue) ctop (plam ttrue)
  (idpair ctop (var 0)) (TId TBool ttrue ttrue).
Proof.
  pose proof (W_bool [] [] (C_nil [])) as HB0.
  pose proof (T_true [] [] (C_nil [])) as Tt0.
  assert (WP0 : wf_ty [] [] (TPath TBool ttrue ttrue))
    by (apply W_path; [exact (wf_ty_dshift _ _ _ HB0) | exact Tt0 | exact Tt0]).
  pose proof (C_cons _ _ _ (C_nil []) WP0) as W1.
  pose proof (W_bool _ _ W1) as HB.
  pose proof (T_true _ _ W1) as Tt.
  assert (Vt : cgv_eq [] [] (TPath TBool ttrue ttrue) ctop (plam ttrue) ttrue ttrue TBool)
    by (intros zeta; exact (cgsem_tm_of _ _ _ _ _ _ _ _ (csem_true _ _ (csem_ctx_of _ _ W1)))).
  pose proof (ggsem_tm_of [] [] (TPath TBool ttrue ttrue) ctop (plam ttrue) _ _ (gsem_T_true _ _)) as It.
  apply (ggsem_T_idpair _ _ _ _ _ _ _ _ _ _ HB); try exact Vt; try exact It; try exact (gsem_W_bool _ _).
  - intros zeta; apply cgsem_ty_of, csem_ty_eq_of, TE_refl; cbn.
    exact (W_id _ _ _ _ _ HB Tt Tt).
  - intros zeta; apply cgsem_ty_of, csem_ty_eq_of, TE_refl; cbn.
    apply W_path; [exact (wf_ty_dshift _ _ _ HB) | exact Tt | exact Tt].
  - exact (cgsem_tm_of _ _ _ _ _ _ _ _ (csem_var _ _ _ _ (csem_ctx_of _ _ W1) (in_here [] _))).
  - exact (ggsem_tm_of _ _ _ _ _ _ _ (gsem_var _ _ _ _ (in_here [] _))).
  - intros Delta tau rho delta (_ & _ & Hh); exact Hh.
Qed.
