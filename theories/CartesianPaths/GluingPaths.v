(** The rules of C1b's path types in the semantic judgments of the
    gluing relation (GluingSemantic.v): formation, abstraction and
    application. A path type is glued to its evaluation, line by line
    under the dimension it binds and at its endpoints; an abstraction's
    application at a dimension equals its body there, by the rule of
    β for paths, and evaluation reads it as the body at that stage.

    Source: Written here, toward Hu, Jang and Pientka, Normalization
    by evaluation for modal dependent type theory, JFP 33, 2023, §7.5
    (Theorem 7.4, the fundamental theorem, p. 36, whose proof the paper
    leaves to its Agda development), with the cases [W_path], [T_plam]
    and [T_papp] of OpenFundamental.v. Departure from the paper's
    model: a path's body is read under a binder of a dimension, after
    any substitution of dimensions, where a λ's body is read under a
    variable of terms, after any weakening.

    System: CartesianPaths. Layer: algorithms.
    Dependencies: CartesianPaths.GluingSemantic, CartesianPaths.Gluing,
    CartesianPaths.GluingReflection, CartesianPaths.OpenFundamental,
    CartesianPaths.EvalStage, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPaths Require Import Gluing GluingReflection GluingSemantic
  OpenFundamental EvalStage.
Import ListNotations.

(** The image at a glued substitution, after a substitution [σ] of
    dimensions, of a type under a path's binder, read at [r]. *)
Lemma ty_line_inst sigma r tau delta A :
  ty_dsubst1 r (ty_dsubst (dup sigma) (ty_subst (dlift tau) (ty_dsubst (dup delta) A)))
  = ty_subst (fun n => tm_dsubst sigma (tau n)) (ty_dsubst (dscons r (dcomp sigma delta)) A).
Proof. now rewrite ty_dsubst1_dup, ty_binder_inst. Qed.

(** An endpoint, after a substitution [σ] of dimensions, is glued at
    one stage to its value there. *)
Lemma rglue_end phi Gamma Delta tau rho delta sigma A a e :
  (forall s, dsubst s e = e) -> glue_env phi Gamma Delta tau rho delta ->
  glued_has_ty phi Gamma a (ty_dsubst1 e A) ->
  rglue (shape_of A) (dctx sigma Delta)
    (ty_subst (fun n => tm_dsubst sigma (tau n)) (ty_dsubst (dscons e (dcomp sigma delta)) A))
    (tm_dsubst sigma (tm_subst tau (tm_dsubst delta a))) (eval a rho delta sigma).
Proof.
  intros Hen Hg Ha; pose proof (proj1 (proj2 (proj2 Hg))) as [[He _] _].
  pose proof (rglue_of_glue _ _ _ _ _ (eval_ext _ _ _ _ _ He (seq_refl _))
    (Ha _ _ _ _ Hg) sigma) as G.
  unfold ty_dsubst1 in G at 1; rewrite shape_of_dsubst in G.
  rewrite ty_dsubst_subst, ty_dsubst_dsubst1, ty_dsubst1_dup, Hen, ty_dsubst_comp in G.
  erewrite ty_dsubst_ext; [exact G |]; intros [|n]; [cbn; symmetry; apply Hen | reflexivity].
Qed.

(** * Formation *)

Lemma glued_W_path phi Gamma A a0 a1 :
  wf_ty phi Gamma (TPath A a0 a1) ->
  glued_wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
  glued_has_ty phi Gamma a0 (ty_dsubst1 d0 A) ->
  glued_has_ty phi Gamma a1 (ty_dsubst1 d1 A) ->
  glued_wf_ty phi Gamma (TPath A a0 a1).
Proof.
  intros HW HA H0 H1 Delta tau rho delta Hg.
  split; [exact (glue_env_wf_ty _ _ _ _ _ _ Hg _ HW) |]; intros sigma.
  cbn [ty_dsubst ty_subst evalty shape_of rglue_ty]; split; [| split];
    [intros r | |]; rewrite ty_line_inst.
  - destruct (HA _ _ _ _ (glue_env_dshift _ _ _ _ _ _ sigma r Hg)) as [_ HL].
    specialize (HL dvar); rewrite dctx_id, ty_dsubst_id in HL; exact HL.
  - apply (rglue_end phi Gamma); [reflexivity | exact Hg | exact H0].
  - apply (rglue_end phi Gamma); [reflexivity | exact Hg | exact H1].
Qed.

(** * Abstraction and application *)

Lemma glued_T_plam phi Gamma A t a0 a1 :
  has_ty phi Gamma (plam t) (TPath A a0 a1) ->
  glued_has_ty (cshift_ctx phi) (dshift_ctx Gamma) t A ->
  glued_has_ty phi Gamma (plam t) (TPath A a0 a1).
Proof.
  intros HT Ht Delta tau rho delta Hg.
  pose proof (proj1 (proj2 (proj2 Hg))) as [[He _] _].
  pose proof (glue_env_has_ty _ _ _ _ _ _ Hg _ _ HT) as Hp.
  cbn [ty_dsubst ty_subst tm_dsubst tm_subst shape_of] in Hp |- *.
  split; [exact Hp |]; intros sigma r.
  pose proof (Ht _ _ _ _ (glue_env_dshift _ _ _ _ _ _ sigma r Hg)) as Hb.
  unfold dcomp in Hb; rewrite <- ty_binder_inst, <- tm_binder_inst in Hb.
  pose proof (has_ty_dsubst sigma _ _ _ Hp) as Hp'; cbn [ty_dsubst tm_dsubst] in Hp'.
  pose proof (E_path_beta _ _ _ _ _ _ r Hp') as Hbeta.
  rewrite ty_dsubst1_dup, tm_dsubst1_dup in Hbeta.
  eapply glue_tm_eq; [eapply glue_req; [exact Hb |] | apply E_sym, Hbeta |].
  - intros k; cbn [eval rapp].
    eapply req_trans; [apply eval_stage, erel_venv; [exact He | apply seq_refl] |].
    apply eval_ext; [| | apply seq_refl].
    + intros n; apply vrel_sym, vshift_comp, He.
    + intros [|n]; [reflexivity |]; symmetry; apply dsubst_dcomp.
  - cbn [tm_dsubst]; rewrite <- ty_dsubst1_dup; eapply T_papp; exact Hp'.
Qed.

Lemma glued_T_papp phi Gamma A a0 a1 t r :
  glued_has_ty phi Gamma t (TPath A a0 a1) -> glued_has_ty phi Gamma (papp t r) (ty_dsubst1 r A).
Proof.
  intros Ht Delta tau rho delta Hg.
  pose proof (proj1 (proj2 (proj2 Hg))) as [[He _] _].
  pose proof (Ht _ _ _ _ Hg) as H; cbn [ty_dsubst ty_subst shape_of glue] in H.
  destruct H as [_ H]; specialize (H dvar (dsubst delta r)).
  rewrite dctx_id, tm_dsubst_id in H.
  unfold ty_dsubst1 at 1; rewrite shape_of_dsubst.
  rewrite ty_dsubst_dsubst1, ty_subst_dsubst1; unfold ty_dsubst1; cbn [tm_dsubst tm_subst].
  eapply glue_req; [exact H |]; intros k; cbn [eval].
  apply rapp_req, (eval_ext _ _ _ _ _ He (seq_refl _)), dcomp_id_r.
Qed.
