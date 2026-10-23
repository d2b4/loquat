(** The gluing of C2's Kan operation at [bool] (Gluing.v), and the rule
    [T_com] at the line [bool] in the glued judgments
    (GluingSemantic.v). Evaluation reads a [com] at [bool]
    (Evaluation.v) as its base at its boundary, as its tube at the
    target where its cofibration holds, and otherwise as the constant
    of a tube and base that read as one constant, or as a stuck [com]
    whose tube is the system of the tube's readings at the unifiers of
    the faces of its cofibration, or out of fuel where a reading is.
    Each defined reading is a normal form of the term ([nf_of]): by
    the boundary rules of [com] and its computation rules at [bool],
    through the equation of the tube and the constant under the
    cofibration (SysFaces.v), and for the stuck [com] by [no_com],
    whose system relates the tube's instances at the faces. A glued
    substitution, extended by the direction of composition at a stage
    where the cofibration holds, is a glued substitution of the tube's
    context. Part (d6c6b) of C2's Dec (docs/plans/c2-dec.md).

    Source: Written here, following C1c's GluingComBool.v
    (CartesianPiSigma), and through it Hu, Jang and Pientka,
    Normalization by evaluation for modal dependent type theory, JFP
    33, 2023, §7.5 (Theorem 7.4, the fundamental theorem, p. 36, whose
    proof the paper leaves to its Agda development). The paper has no
    Kan operation. Departure from C1c: a reading is related to the term
    by normal forms as a relation, so the stuck [com] is related by
    [no_com] where C1c equates it with the [com] of the system by
    [E_com], and C1c's ComFaces.v is not needed.

    System: CartesianGlue. Layer: algorithms.
    Dependencies: CartesianGlue.GluingSemantic, CartesianGlue.EvalStage,
    CartesianGlue.GluingPaths, CartesianGlue.OpenInstances,
    CartesianGlue.SysFaces, CartesianGlue.NfOfUnique,
    CartesianInterval.Faces, CartesianInterval.Instances,
    CartesianInterval.InstanceLaws, CartesianInterval.Entailment, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianInterval Require Import Faces.
From Loquat.CartesianInterval Require Instances InstanceLaws Entailment.
From Loquat.CartesianGlue Require Export GluingSemantic.
From Loquat.CartesianGlue Require Import EvalStage GluingPaths OpenInstances SysFaces NfOfUnique.
Import ListNotations.

(** * The system of a stuck composition *)

(** The system of the tube's readings at the faces' unifiers, under
    the binder of the direction, is related to the tube when each
    reading is a normal form of the tube's instance at its face. *)
Lemma rsys_nfsys Gamma T u f es s :
  (forall e, In e es -> proper e = true) ->
  (forall e n, In e es -> f e = Some n ->
     nf_of (dctx (dup (face_mgu e)) Gamma) (ty_dsubst (dup (face_mgu e)) T)
       (tm_dsubst (dup (face_mgu e)) u) n) ->
  rsys es f = Some s -> nfsys_of Gamma T u cshift (fun e => dup (face_mgu e)) es s.
Proof.
  revert s; induction es as [| e es IH]; intros s Hp He Hs; cbn [rsys] in Hs.
  - injection Hs as <-; apply ns_nil.
  - destruct (f e) as [n |] eqn:Hn; [| discriminate].
    destruct (rsys es f) as [s' |] eqn:Hs'; [| discriminate]; injection Hs as <-.
    apply ns_cons; [now apply Hp; left | exact (He e n (or_introl eq_refl) Hn) |].
    apply IH; [intros e' H; apply Hp; now right | intros e' n' H; apply He; now right | reflexivity].
Qed.

(** A term with the normal form [true] or [false] equals it. *)
Lemma nf_of_canon Gamma u c : c = ttrue \/ c = tfalse ->
  nf_of Gamma TBool u c -> tm_eq [] Gamma u c TBool.
Proof.
  intros Hc H; pose proof (nf_of_typed _ _ _ _ H) as Hu.
  pose proof (has_ty_wf_ctx _ _ _ _ Hu) as HG.
  apply (nf_of_unique _ _ _ _ c H).
  destruct Hc as [-> | ->]; [apply nf_true | apply nf_false]; apply E_refl; constructor; exact HG.
Qed.

(** * One stage *)

Section Stage.

Variables (Delta : list ty) (r r' : dim) (a : cof) (t b : tm) (tv : val) (bv : rd).
Hypotheses (HD : wf_ctx [] Delta) (HK : kan_ok [] Delta TBool r r' a t b)
  (Ht : forall theta, entails [] (csubst theta (cshift a)) ->
     rglued SBool (dctx theta (dshift_ctx Delta)) TBool (tm_dsubst theta t) (tv theta))
  (Hb : rglued SBool Delta TBool b bv).

(** The tube's reading at a face's unifier is a normal form of its
    instance there. *)
Lemma tube_face e n :
  In e (faces a) -> rnfo (tv (dup (face_mgu e))) = Some n ->
  nf_of (dctx (dup (face_mgu e)) (dshift_ctx Delta)) TBool (tm_dsubst (dup (face_mgu e)) t) n.
Proof.
  intros He Hn.
  assert (Ha : entails [] (csubst (dup (face_mgu e)) (cshift a))).
  { rewrite csubst_up_shift.
    exact (entails_shift [] _ (InstanceLaws.sat_entails_nil _ _ (face_mgu_sat_cof _ _ He))). }
  destruct (Ht _ Ha) as [_ [_ E]]; exact (E n Hn).
Qed.

Lemma rglued_com_bool :
  rglued SBool Delta TBool (com TBool r r' a t b)
    (if dim_eqb r r' then bv
     else if decide [] a then tv (dscons r' dvar)
     else rstuck r r' a tv bv).
Proof.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ HK) as Hcom.
  change (ty_dsubst1 r' TBool) with TBool in Hcom.
  pose proof HK as (_ & Htt & _); cbn [cshift_ctx map] in Htt.
  pose proof (proj2 Hb) as [Hbn Eb].
  split; [exact Hcom |].
  destruct (dim_eqb r r') eqn:Er; [apply dim_eqb_spec in Er; subst r' |].
  { (* The boundary: the base. *)
    split; [exact Hbn |]; intros u Hu.
    apply (nf_conv _ _ _ _ _ _ (Eb u Hu)); [| apply TE_refl, W_bool, HD].
    apply E_sym, (E_com_refl _ _ TBool r r a t b Hcom), Entailment.E_refl. }
  destruct (decide [] a) eqn:Ea.
  { (* The cofibration holds: the tube at the target. *)
    assert (Ha : entails [] (csubst (dscons r' dvar) (cshift a))).
    { change (entails [] (csubst1 r' (cshift a))); rewrite csubst1_shift.
      now apply decide_sound. }
    destruct (Ht _ Ha) as [_ [Htn E]]; rewrite dctx_dscons_dshift, dctx_id in E.
    split; [exact Htn |]; intros u Hu.
    apply (nf_conv _ _ _ _ _ _ (E u Hu)); [| apply TE_refl, W_bool, HD].
    exact (E_sym _ _ _ _ _ (E_com_tube _ _ TBool r r' a t b Hcom (decide_sound _ _ Ea))). }
  unfold rstuck; cbv zeta.
  set (F := faces a); set (f := fun e => rnfo (tv (dup (face_mgu e)))).
  destruct (rnfo bv) as [bn |] eqn:Ebn; [| split; [exact I | discriminate]].
  destruct (rsys F f) as [T |] eqn:ET; [| split; [exact I | discriminate]].
  assert (Hbe : forall c u, bool_eqb c u = true -> u = c /\ (c = ttrue \/ c = tfalse))
    by (intros [] []; cbn; try discriminate; auto).
  pose proof (Eb bn eq_refl) as Ebb.
  split; [destruct (_ && _); exact I |]; intros u Hu.
  destruct (_ && _) eqn:Ec; injection Hu as <-.
  - (* A constant tube and base: the constant. *)
    apply andb_true_iff in Ec as [Ec Ecs]; rewrite forallb_forall in Ecs.
    destruct (Hbe _ _ Ec) as [_ Hc].
    assert (Htc : tm_eq [cshift a] (dshift_ctx Delta) t bn TBool).
    { apply (tm_eq_faces cshift (fun e => dup (face_mgu e)) F);
        [exact sys_ok_tube | apply faces_proper | reflexivity | reflexivity | | | exact Htt |].
      - intros e He; specialize (Ecs e He); unfold f in Ecs.
        destruct (rnfo (tv (dup (face_mgu e)))) as [n |] eqn:En; [| discriminate].
        destruct (Hbe _ _ Ecs) as [-> _].
        replace (tm_dsubst _ bn) with bn by (destruct Hc as [-> | ->]; reflexivity).
        exact (nf_of_canon _ _ _ Hc (tube_face e _ He En)).
      - exact (entails_shift [a] _ (faces_cover a Ea)).
      - pose proof (has_ty_wf_ctx _ _ _ _ Htt) as HG.
        destruct Hc as [-> | ->]; constructor; exact HG. }
    pose proof (nf_of_canon _ _ _ Hc Ebb) as Ebc.
    destruct Hc as [Hc | Hc]; rewrite Hc in Htc, Ebc |- *;
      [apply nf_true, E_com_true | apply nf_false, E_com_false]; assumption.
  - (* Otherwise the stuck [com], whose tube is the system of the faces. *)
    apply nf_ne, no_com; [exact Hcom | exact (faces_cover a Ea) | | | exact Ebb].
    + apply (disj_elim _ F); [apply E_hyp; now left |].
      intros e He; apply (entails_weaken _ _ (faces_sound _ _ He)).
      intros c [<- | []]; now left.
    + refine (rsys_nfsys _ _ _ f _ _ (faces_proper _) _ ET).
      intros e n He En; exact (tube_face e n He En).
Qed.

End Stage.

(** * The tube of a glued substitution *)

(** A glued substitution, under the direction of composition and at a
    stage [θ] where the cofibration [α] holds, glues the tube's
    context. *)
Lemma glued_env_tube phi Gamma Delta tau rho delta a theta :
  glued_env phi Gamma Delta tau rho delta ->
  entails [] (csubst theta (cshift (csubst delta a))) ->
  glued_env (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) (dctx theta (dshift_ctx Delta))
    (fun k => tm_dsubst theta (dlift tau k)) (venv theta (venv dshift rho))
    (dcomp theta (dup delta)).
Proof.
  intros Hg Ha.
  destruct (glued_env_dsubst theta _ _ _ _ _ _
    (glued_env_line (dvar 0) _ _ _ _ _ _ (glued_env_dsubst dshift _ _ _ _ _ _ Hg))) as (Hs & HG).
  split; [apply Instances.sat_cons; [exact Hs |] | exact HG].
  rewrite <- csubst_up_shift, csubst_comp in Ha; exact Ha.
Qed.

(** The tube's value, as evaluation reads it at the identity stage, is
    glued at each stage where the cofibration holds. *)
Lemma glued_tube phi Gamma Delta tau rho delta a t A theta n :
  glued_has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A ->
  glued_env phi Gamma Delta tau rho delta ->
  entails [] (csubst theta (cshift (csubst delta a))) ->
  rglued (shape_of A) (dctx theta (dshift_ctx Delta))
    (ty_dsubst theta (ty_subst (dlift tau) (ty_dsubst (dup delta) A)))
    (tm_dsubst theta (tm_subst (dlift tau) (tm_dsubst (dup delta) t)))
    (eval n t (venv dshift (venv dvar rho)) (dup (dcomp dvar delta)) theta).
Proof.
  intros Gt Hg Ha; pose proof Hg as (_ & _ & Hr & _).
  pose proof (glued_at _ _ _ _ _ _ _ _ n Gt (glued_env_tube _ _ _ _ _ _ _ _ Hg Ha)) as G.
  rewrite ty_dsubst_subst, ty_dsubst_comp, tm_dsubst_subst, tm_dsubst_comp.
  eapply rglued_req; [| exact G]; apply rrel_req.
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
    [exact (glued_at_bot _ _ _ _ _ _ _ _ _ Hg Hcom) |].
  pose proof Hg as (Hs & HD & _).
  pose proof (kan_ok_subst _ _ _ _ _ _ _ _ _
    (kan_ok_inst_ctx _ _ _ _ _ _ _ _ delta HK Hs) (glued_env_ok _ _ _ _ _ _ Hg) HD) as HK'.
  change (eval (S n) (com TBool r r' a t b) rho delta dvar) with
    (let d := dcomp dvar delta in
     let T := eval n t (venv dshift (venv dvar rho)) (dup d) in
     if dim_eqb (dsubst d r) (dsubst d r') then eval n b rho delta dvar
     else if decide [] (csubst d a) then T (dscons (dsubst d r') dvar)
     else rstuck (dsubst d r) (dsubst d r') (csubst d a) T (eval n b rho delta dvar)).
  cbv zeta; rewrite !(dsubst_ext (dcomp dvar delta) delta), (csubst_ext (dcomp dvar delta) delta)
    by (intros i; apply dsubst_id).
  cbn [shape_of ty_dsubst ty_subst tm_dsubst tm_subst].
  apply rglued_com_bool; [exact HD | | |].
  - exact HK'.
  - intros theta Hth; exact (glued_tube _ _ _ _ _ _ _ _ TBool theta n Gt Hg Hth).
  - exact (glued_at _ _ _ _ _ _ _ _ n Gb Hg).
Qed.
