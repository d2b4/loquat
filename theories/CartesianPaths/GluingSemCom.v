(** The rule of [com] in the semantic judgments of C1b's gluing
    relation (GluingSemantic.v). Evaluation reads a [com] at each stage
    as [vcom] of the values of its line, its tube and its base, in the
    environment extended by the direction of composition; a glued
    substitution, so extended, glues the line and, where the
    cofibration holds, the tube, and GluingCom.v's [rglue_com] glues
    the composition.

    Source: Written here, toward Hu, Jang and Pientka, Normalization
    by evaluation for modal dependent type theory, JFP 33, 2023, §7.5
    (Theorem 7.4, the fundamental theorem, p. 36, whose proof the paper
    leaves to its Agda development), with the premises of NbeSemCom.v's
    [fund_T_com]. The paper has no Kan operation.

    System: CartesianPaths. Layer: algorithms.
    Dependencies: CartesianPaths.GluingSemantic, CartesianPaths.Gluing,
    CartesianPaths.GluingReflection, CartesianPaths.GluingCom,
    CartesianPaths.KanTyping, CartesianPaths.OpenFundamental,
    CartesianPaths.NbeEnv, CartesianPaths.EvalLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPaths Require Import NbeEnv EvalLaws GluingSemantic Gluing GluingReflection
  GluingCom KanTyping.
From Loquat.CartesianPaths Require OpenFundamental.
Import ListNotations.

(** * Glued substitutions under the direction of composition *)

(** A glued substitution read at pointwise equal stages, environments
    and substitutions. *)
Lemma glue_env_ext phi Gamma Delta tau tau' rho rho' delta delta' :
  glue_env phi Gamma Delta tau rho delta -> (forall n, tau n = tau' n) ->
  erel rho rho' -> seq delta delta' -> glue_env phi Gamma Delta tau' rho' delta'.
Proof.
  intros (Hs & HD & [Hg Hn] & H) Ht He Hd;
    split; [exact (sat_seq _ _ _ Hd Hs) | split; [exact HD | split]].
  - split; [exact (nbe_good_ext _ _ _ _ _ _ He Hd Hg) |
      exact (nbe_natural_ext _ _ _ _ _ _ He Hd Hn)].
  - intros n A HA; rewrite <- Ht, <- (ty_subst_ext _ _ _ Ht), <- (ty_dsubst_ext _ _ _ Hd).
    apply Gluing.glue_req with (rho n); [exact (H n A HA) | intros sigma; apply He, seq_refl].
Qed.

(** At stage [k], under the direction of composition, as evaluation
    reads a [com]'s line and tube. *)
Lemma glue_env_dup phi Gamma Delta tau rho delta k :
  glue_env phi Gamma Delta tau rho delta ->
  glue_env (cshift_ctx phi) (dshift_ctx Gamma) (dshift_ctx (dctx k Delta))
    (fun n => tm_dshift (tm_dsubst k (tau n))) (venv dshift (venv k rho))
    (dup (dcomp k delta)).
Proof.
  intros Hg; pose proof (glue_env_dshift _ _ _ _ _ _ (dcomp dshift k) (dvar 0) Hg) as G.
  replace (dshift_ctx (dctx k Delta)) with (dctx (dcomp dshift k) Delta)
    by (symmetry; apply dctx_comp).
  eapply glue_env_ext;
    [exact G | | apply erel_venv_comp; [apply Hg | apply seq_refl] | apply dup_dscons_seq].
  intros n; unfold tm_dshift; rewrite tm_dsubst_comp; reflexivity.
Qed.

(** The same, after a further substitution [θ] of dimensions, at which
    the tube's cofibration may hold. *)
Lemma glue_env_dup_at phi Gamma Delta tau rho delta k theta :
  glue_env phi Gamma Delta tau rho delta ->
  glue_env (cshift_ctx phi) (dshift_ctx Gamma) (dctx theta (dshift_ctx (dctx k Delta)))
    (fun n => tm_dsubst theta (tm_dshift (tm_dsubst k (tau n))))
    (venv theta (venv dshift (venv k rho))) (dcomp theta (dup (dcomp k delta))).
Proof.
  intros Hg; pose proof Hg as (_ & _ & [[He _] _] & _).
  pose proof (glue_env_dshift _ _ _ _ _ _ (dcomp (dcomp theta dshift) k) (theta 0) Hg) as G.
  replace (dctx theta (dshift_ctx (dctx k Delta)))
    with (dctx (dcomp (dcomp theta dshift) k) Delta).
  2:{ unfold dshift_ctx; change (map ty_dshift (dctx k Delta)) with (dctx dshift (dctx k Delta)).
      rewrite !dctx_comp; apply map_ext; intros B; apply ty_dsubst_ext; reflexivity. }
  eapply glue_env_ext; [exact G | | |].
  - intros n; unfold tm_dshift; rewrite !tm_dsubst_comp; reflexivity.
  - intros n; eapply vrel_trans; [apply (erel_venv_comp _ _ _ _ He (seq_refl _)) |].
    apply (erel_venv_comp _ _ _ _ (erel_venv _ _ _ _ He (seq_refl k)) (seq_refl _)).
  - intros [| n]; [reflexivity |]; unfold dcomp, dup; cbn.
    rewrite <- !dsubst_dcomp; reflexivity.
Qed.

(** * The rule *)

Lemma glued_T_com phi Gamma A r r' a t b :
  kan_ok phi Gamma A r r' a t b ->
  glued_wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
  glued_has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A ->
  glued_has_ty phi Gamma b (ty_dsubst1 r A) ->
  glued_has_ty phi Gamma (com A r r' a t b) (ty_dsubst1 r' A).
Proof.
  intros HK GA Gt Gb Delta tau rho delta Hg.
  pose proof Hg as (Hs & HD & [[He _] _] & _).
  pose proof (glue_env_has_ty _ _ _ _ _ _ Hg _ _ (has_ty_kan _ _ _ _ _ _ _ _ HK)) as Hcom.
  apply glue_of_rglue; [exact Hcom |]; intros k; cbn [tm_dsubst tm_subst eval].
  (* The line, the tube and the base at stage [k], under the direction. *)
  set (tk := fun n => tm_dshift (tm_dsubst k (tau n))).
  assert (Eup : forall n, dsubst (dup k) (dup delta n) = dup (dcomp k delta) n).
  { intros [| n]; [reflexivity |]; cbn; unfold dcomp; rewrite <- !dsubst_dcomp; reflexivity. }
  assert (Etau : forall n, tm_dsubst (dup k) (dlift tau n) = tk n).
  { intros n; unfold tk, dlift, tm_dshift; rewrite !tm_dsubst_comp; reflexivity. }
  assert (EA : ty_dsubst (dup k) (ty_subst (dlift tau) (ty_dsubst (dup delta) A))
               = ty_subst tk (ty_dsubst (dup (dcomp k delta)) A)).
  { rewrite ty_dsubst_subst, ty_dsubst_comp, (ty_dsubst_ext _ _ _ Eup).
    apply ty_subst_ext, Etau. }
  assert (Et : tm_dsubst (dup k) (tm_subst (dlift tau) (tm_dsubst (dup delta) t))
               = tm_subst tk (tm_dsubst (dup (dcomp k delta)) t)).
  { rewrite tm_dsubst_subst, tm_dsubst_comp, (tm_dsubst_ext _ _ _ Eup).
    apply tm_subst_ext, Etau. }
  pose proof (kan_ok_dsubst k _ _ _ _ _ _ _ _
    (OpenFundamental.kan_ok_subst _ _ _ _ _ _ _ _ _
      (OpenFundamental.kan_ok_inst_ctx _ _ _ _ _ _ _ _ delta HK Hs)
      (glue_env_ok _ _ _ _ _ _ Hg) HD)) as HKk; cbn [map] in HKk.
  replace (shape_of (ty_dsubst1 r' A)) with (shape_of A)
    by (unfold ty_dsubst1; now rewrite shape_of_dsubst).
  rewrite ty_dsubst_dsubst1, ty_subst_dsubst1, ty_dsubst_dsubst1, csubst_comp.
  rewrite csubst_comp in HKk; rewrite EA, Et in HKk |- *.
  apply (rglue_com _ _ _ _ _ _ _ _ _ _ _ (wf_ctx_dsubst k _ HD) HKk).
  - exact (proj2 (GA _ _ _ _ (glue_env_dup _ _ _ _ _ _ k Hg))).
  - (* The tube, at a stage where its cofibration holds. *)
    intros theta Hth.
    pose proof (glue_env_dup_at _ _ _ _ _ _ k theta Hg) as (Hs' & HD' & Hn' & Hv').
    assert (Hgt : glue_env (cshift a :: cshift_ctx phi) (dshift_ctx Gamma)
      (dctx theta (dshift_ctx (dctx k Delta))) (fun n => tm_dsubst theta (tk n))
      (venv theta (venv dshift (venv k rho))) (dcomp theta (dup (dcomp k delta)))).
    { split; [apply Fundamental.sat_cons; [exact Hs' |] |
        split; [exact HD' | split; [apply NbeSemantic.nbe_env_cof, Hn' | exact Hv']]].
      unfold cshift in Hth |- *; rewrite csubst_comp in Hth; rewrite csubst_comp in Hth.
      rewrite csubst_comp; erewrite csubst_ext; [exact Hth |].
      intros n; unfold dcomp, dup; cbn; rewrite <- dsubst_dcomp; reflexivity. }
    assert (He' : erel (venv dshift (venv k rho)) (venv dshift (venv k rho)))
      by (apply erel_venv; [apply erel_venv; [exact He | apply seq_refl] | apply seq_refl]).
    pose proof (eval_ext t _ _ (dcomp theta (dup (dcomp k delta))) _
      (erel_venv _ _ _ _ He' (seq_refl theta)) (seq_refl _)) as Vt.
    pose proof (rglue_of_glue _ _ _ _ _ Vt (Gt _ _ _ _ Hgt) dvar) as R.
    rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in R.
    rewrite ty_dsubst_subst, tm_dsubst_subst, ty_dsubst_comp, tm_dsubst_comp.
    eapply rglue_req; [exact R |]; apply req_sym, eval_stage, He'.
  - (* The base. *)
    pose proof (eval_ext b _ _ delta delta He (seq_refl _)) as Vb.
    pose proof (rglue_of_glue _ _ _ _ _ Vb (Gb _ _ _ _ Hg) k) as R.
    replace (shape_of (ty_dsubst1 r A)) with (shape_of A) in R
      by (unfold ty_dsubst1; now rewrite shape_of_dsubst).
    rewrite ty_dsubst_dsubst1, ty_subst_dsubst1, ty_dsubst_dsubst1, EA in R.
    eapply rglue_req; [exact R |]; apply Vb; intros n; symmetry; apply dsubst_id.
Qed.
