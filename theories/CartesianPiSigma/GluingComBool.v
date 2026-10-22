(** The gluing of C1c's Kan operation at [bool] (Gluing.v), and the rule
    [T_com] at the line [bool] in the glued judgments
    (GluingSemantic.v). Evaluation reads a [com] at [bool]
    (Evaluation.v) as its base at its boundary, as its tube at the
    target where its cofibration holds, and otherwise as the constant
    of a tube and base that read as one constant, or as a stuck [com]
    whose tube is the system of the tube's readings at the unifiers of
    the faces of its cofibration, or out of fuel where a reading is.
    The term equals each defined reading, by the boundary rules of
    [com], its computation rules at [bool], and its congruence, through
    the equation of the tube and that system under the cofibration
    (ComFaces.v). A glued substitution, extended by the direction of
    composition at a stage where the cofibration holds, is a glued
    substitution of the tube's context.

    Source: Written here, following C1b's GluingComBool.v and
    GluingSemCom.v (CartesianPaths), and through them Hu, Jang and
    Pientka, Normalization by evaluation for modal dependent type
    theory, JFP 33, 2023, §7.5 (Theorem 7.4, the fundamental theorem,
    p. 36, whose proof the paper leaves to its Agda development). The
    paper has no Kan operation. Departure from C1b: readings are
    partial, so the stuck [com] and its system may be out of fuel.

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.GluingSemantic, CartesianPiSigma.ComFaces,
    CartesianPiSigma.KanTyping, CartesianPiSigma.EvalStage,
    CartesianPiSigma.CofStability, CartesianPiSigma.CtxConv,
    CartesianPiSigma.GluingPaths, CartesianPiSigma.DimConv,
    CartesianPiSigma.OpenInstances, CartesianInterval.Stability,
    CartesianInterval.Decision, CartesianInterval.Faces,
    CartesianInterval.Unifiers,
    CartesianInterval.Instances, CartesianInterval.InstanceLaws,
    CartesianInterval.Entailment, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Import Stability Decision Faces Unifiers.
From Loquat.CartesianInterval Require Instances InstanceLaws Entailment.
From Loquat.CartesianPiSigma Require Export GluingSemantic.
From Loquat.CartesianPiSigma Require Import ComFaces KanTyping EvalStage CofStability CtxConv
  GluingPaths DimConv OpenInstances.
Import ListNotations.

(** * One stage *)

Section Stage.

Variables (Delta : list ty) (r r' : dim) (a : cof) (t b : tm) (tv : val) (bv : rd).
Hypotheses (HD : wf_ctx [] Delta) (HK : kan_ok [] Delta TBool r r' a t b)
  (Ht : forall theta, entails [] (csubst theta (cshift a)) ->
     rglue SBool (dctx theta (dshift_ctx Delta)) TBool (tm_dsubst theta t) (tv theta))
  (Hb : rglue SBool Delta TBool b bv).

(** The tube at a face of [α] equals its reading at the face's
    unifier, where that is defined. *)
Lemma tube_face e u :
  In e (faces a) -> rnfo (tv (dup (face_mgu e))) = Some u ->
  tm_eq [cshift (eqc e); cshift a] (dshift_ctx Delta) t u TBool.
Proof.
  intros He Hu; set (psi := [cshift (eqc e); cshift a]).
  assert (Hun : entails_unifier psi (dup (face_mgu e))).
  { intros k; apply (entails_weaken _ _ (face_unifier_shift a e He k)).
    intros c [<- | []]; now left. }
  assert (HG : wf_ctx psi (dshift_ctx Delta))
    by exact (proj1 judg_cof_le _ _ (wf_ctx_dshift _ _ HD) psi (cof_le_nil _)).
  destruct HK as (_ & Htt & _); cbn [cshift_ctx map] in Htt.
  assert (Hpt : has_ty psi (dshift_ctx Delta) t TBool) by now apply has_ty_cof_weaken.
  assert (Ha : entails [] (csubst (dup (face_mgu e)) (cshift a))).
  { rewrite csubst_up_shift.
    exact (entails_shift [] _ (InstanceLaws.sat_entails_nil _ _ (face_mgu_sat_cof _ _ He))). }
  destruct (Ht _ Ha) as [_ [_ E]].
  apply E_trans with (tm_dsubst (dup (face_mgu e)) t);
    [exact (tm_eq_dsubst_conv _ _ _ _ _ Hpt Hun) |].
  exact (tm_eq_unifier _ _ _ _ _ _ Hun HG (E u Hu)).
Qed.

Lemma rglue_com_bool :
  rglue SBool Delta TBool (com TBool r r' a t b)
    (if dim_eqb r r' then bv
     else if decide [] a then tv (dscons r' dvar)
     else rstuck r r' a tv bv).
Proof.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ HK) as Hcom.
  change (ty_dsubst1 r' TBool) with TBool in Hcom.
  pose proof HK as (_ & Htt & _); cbn [cshift_ctx map] in Htt.
  pose proof (proj2 Hb) as [Hbn Eb]; cbn in Eb.
  split; [exact Hcom |].
  destruct (dim_eqb r r') eqn:Er; [apply dim_eqb_spec in Er; subst r' |].
  { (* The boundary: the base. *)
    split; [exact Hbn |]; intros u Hu.
    apply E_trans with b; [| exact (Eb u Hu)].
    apply (E_com_refl _ _ TBool r r a t b Hcom), Entailment.E_refl. }
  destruct (decide [] a) eqn:Ea.
  { (* The cofibration holds: the tube at the target. *)
    assert (Ha : entails [] (csubst (dscons r' dvar) (cshift a))).
    { change (entails [] (csubst1 r' (cshift a))); rewrite csubst1_shift.
      now apply decide_sound. }
    destruct (Ht _ Ha) as [_ [Htn E]]; rewrite dctx_dscons_dshift, dctx_id in E.
    split; [exact Htn |]; intros u Hu.
    apply E_trans with (tm_dsubst1 r' t); [| exact (E u Hu)].
    exact (E_com_tube _ _ TBool r r' a t b Hcom (decide_sound _ _ Ea)). }
  unfold rstuck; cbv zeta.
  set (F := faces a); set (f := fun e => rnfo (tv (dup (face_mgu e)))).
  destruct (rnfo bv) as [bn |] eqn:Ebn; [| split; [exact I | discriminate]].
  destruct (rsys F f) as [T |] eqn:ET; [| split; [exact I | discriminate]].
  assert (Hbe : forall c u, bool_eqb c u = true -> u = c /\ (c = ttrue \/ c = tfalse))
    by (intros [] []; cbn; try discriminate; auto).
  assert (Hcov : entails [cshift a] (cshift (disj F)))
    by exact (entails_shift [a] _ (faces_cover a Ea)).
  assert (HG : wf_ctx [cshift a] (dshift_ctx Delta))
    by exact (proj1 judg_cof_le _ _ (wf_ctx_dshift _ _ HD) _ (cof_le_nil _)).
  pose proof (Eb bn eq_refl) as Ebb.
  split; [destruct (_ && _); exact I |]; intros u Hu.
  destruct (_ && _) eqn:Ec; injection Hu as <-.
  - (* A constant tube and base: the constant. *)
    apply andb_true_iff in Ec as [Ec Ecs]; rewrite forallb_forall in Ecs.
    destruct (Hbe _ _ Ec) as [_ Hc].
    assert (Htc : tm_eq [cshift a] (dshift_ctx Delta) t bn TBool).
    { apply (tm_eq_faces F); [exact Hcov | exact HG | exact Htt | |].
      - destruct Hc as [-> | ->]; constructor; exact HG.
      - intros e He; specialize (Ecs e He); unfold f in Ecs.
        destruct (rnfo (tv (dup (face_mgu e)))) as [n |] eqn:En; [| discriminate].
        destruct (Hbe _ _ Ecs) as [-> _]; exact (tube_face e bn He En). }
    destruct Hc as [Hc | Hc]; rewrite Hc in Htc, Ebb |- *;
      [apply E_com_true | apply E_com_false]; assumption.
  - (* Otherwise the stuck [com], whose tube is the system of the faces. *)
    eapply E_com; try apply Entailment.E_refl;
      [exact Hcom | apply TE_refl, W_bool, wf_ctx_dshift, HD | | | | exact Ebb].
    + exact (faces_cover a Ea).
    + apply (disj_elim _ F); [apply E_hyp; now left |].
      intros e He; apply (entails_weaken _ _ (faces_sound _ _ He)).
      intros c [<- | []]; now left.
    + exact (tm_eq_rsys F f _ _ _ _ ET Hcov HG Htt (fun e n He En => tube_face e n He En)).
Qed.

End Stage.

(** * The tube of a glued substitution *)

Lemma erel_venv_id rho : erel rho rho -> erel (venv dvar rho) rho.
Proof. intros H k s s' Hs; apply H, Hs. Qed.

(** A glued substitution, under the direction of composition and at a
    stage [θ] where the cofibration [α] holds, glues the tube's
    context. *)
Lemma glue_env_tube phi Gamma Delta tau rho delta a theta :
  glue_env phi Gamma Delta tau rho delta ->
  entails [] (csubst theta (cshift (csubst delta a))) ->
  glue_env (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) (dctx theta (dshift_ctx Delta))
    (fun k => tm_dsubst theta (dlift tau k)) (venv theta (venv dshift rho))
    (dcomp theta (dup delta)).
Proof.
  intros Hg Ha.
  destruct (glue_env_dsubst theta _ _ _ _ _ _
    (glue_env_line (dvar 0) _ _ _ _ _ _ (glue_env_dsubst dshift _ _ _ _ _ _ Hg))) as (Hs & HG).
  split; [apply Instances.sat_cons; [exact Hs |] | exact HG].
  rewrite <- csubst_up_shift, csubst_comp in Ha; exact Ha.
Qed.

(** The tube's value, as evaluation reads it at the identity stage, is
    glued at each stage where the cofibration holds. *)
Lemma glued_tube phi Gamma Delta tau rho delta a t A theta n :
  glued_has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A ->
  glue_env phi Gamma Delta tau rho delta ->
  entails [] (csubst theta (cshift (csubst delta a))) ->
  rglue (shape_of A) (dctx theta (dshift_ctx Delta))
    (ty_dsubst theta (ty_subst (dlift tau) (ty_dsubst (dup delta) A)))
    (tm_dsubst theta (tm_subst (dlift tau) (tm_dsubst (dup delta) t)))
    (eval n t (venv dshift (venv dvar rho)) (dup (dcomp dvar delta)) theta).
Proof.
  intros Gt Hg Ha; pose proof Hg as (_ & _ & Hr & _).
  pose proof (glued_at _ _ _ _ _ _ _ _ n Gt (glue_env_tube _ _ _ _ _ _ _ _ Hg Ha)) as G.
  rewrite ty_dsubst_subst, ty_dsubst_comp, tm_dsubst_subst, tm_dsubst_comp.
  eapply rglue_req; [| exact G]; apply rrel_req.
  assert (He : erel (venv dshift (venv dvar rho)) (venv dshift (venv dvar rho)))
    by (apply erel_venv; [apply erel_venv |]; auto using seq_refl).
  eapply rrel_trans; [apply eval_stage, He |].
  apply (proj1 (eval_vrel n)); [| | apply seq_refl].
  - apply erel_venv; [apply erel_venv; [apply erel_venv_id, Hr |] |]; apply seq_refl.
  - apply dcomp_seq; [apply seq_refl | apply dup_seq, dcomp_id_l].
Qed.

(** * The rule at the line [bool] *)

Lemma glued_T_com_bool phi Gamma r r' a t b :
  kan_ok phi Gamma TBool r r' a t b ->
  glued_has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t TBool ->
  glued_has_ty phi Gamma b TBool ->
  glued_has_ty phi Gamma (com TBool r r' a t b) TBool.
Proof.
  intros HK Gt Gb; pose proof (has_ty_kan _ _ _ _ _ _ _ _ HK) as Hcom.
  change (ty_dsubst1 r' TBool) with TBool in Hcom.
  apply glued_has_ty_intro; intros Delta tau rho delta Hg [| n];
    [exact (glued_bot _ _ _ _ _ _ _ _ _ Hg Hcom) |].
  pose proof Hg as (Hs & HD & _).
  pose proof (kan_ok_subst _ _ _ _ _ _ _ _ _
    (kan_ok_inst_ctx _ _ _ _ _ _ _ _ delta HK Hs) (glue_env_ok _ _ _ _ _ _ Hg) HD) as HK'.
  change (eval (S n) (com TBool r r' a t b) rho delta dvar) with
    (let d := dcomp dvar delta in
     let T := eval n t (venv dshift (venv dvar rho)) (dup d) in
     if dim_eqb (dsubst d r) (dsubst d r') then eval n b rho delta dvar
     else if decide [] (csubst d a) then T (dscons (dsubst d r') dvar)
     else rstuck (dsubst d r) (dsubst d r') (csubst d a) T (eval n b rho delta dvar)).
  cbv zeta; rewrite !(dsubst_ext (dcomp dvar delta) delta), (csubst_ext (dcomp dvar delta) delta)
    by (intros i; apply dsubst_id).
  cbn [shape_of ty_dsubst ty_subst tm_dsubst tm_subst].
  apply rglue_com_bool; [exact HD | | |].
  - exact HK'.
  - intros theta Hth; exact (glued_tube _ _ _ _ _ _ _ _ TBool theta n Gt Hg Hth).
  - exact (glued_at _ _ _ _ _ _ _ _ n Gb Hg).
Qed.
