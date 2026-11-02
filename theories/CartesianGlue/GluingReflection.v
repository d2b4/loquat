(** Reflection and reification for C2's gluing relation (Gluing.v), at
    a glued type (GluingTypes.v), stated by C2's normal forms as a
    relation (NfOf.v): a term related to a neutral normal form is glued
    to the neutral's reflection at the type's closure, at one stage, and
    a term glued to a regular value is related to the value's readback
    at the closure, whenever the readback is defined. The two are
    proved together, by induction on the shape, as in C1c. At a Glue
    type whose cofibration holds, both are the part's; off it,
    reflection relates the [unglue] to the neutral [unglue] readback
    writes ([no_unglue]), along the cofibration the closure gives at the
    stage, and reification relates the term to a [glue] ([nf_glue]),
    whose system's entries are the readbacks at the faces' stages,
    reified at the term's instances, and whose base is the readback of
    the [unglue], glued through the equivalence's function where the
    cofibration holds ([glued_ty_equiv]). Both are stated at a shape
    with the type's skeleton, which the closure of the gluing relation
    under judgmental equality asks (GluingConv.v). Reification of
    types is GluingReifyTy.v. Part (d6c3c) of C2's Dec
    (docs/plans/c2-dec.md).

    Source: Written here, following C1c's GluingReflection.v
    (CartesianPiSigma), after Hu, Jang and Pientka, Normalization by
    evaluation for modal dependent type theory, JFP 33, 2023, §7.3.2
    (Theorem 7.2, realizability, p. 34). Departures: reflection is of
    a term related to a neutral normal form, not of the term itself,
    and reification concludes the relation to the readback, not an
    equality; the clauses at Glue types, which C1c lacks.

    System: CartesianGlue. Layer: algorithms.
    Dependencies: CartesianGlue.GluingReflectionLaws,
    CartesianGlue.NfOfRen, CartesianGlue.SysFaces,
    CartesianGlue.EvalStage, CartesianInterval.FacesCanon,
    CartesianInterval.InstanceLaws, CartesianInterval.StageDecisions,
    CartesianInterval.FaceSystems, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import FacesCanon InstanceLaws StageDecisions FaceSystems.
From Loquat.CartesianGlue Require Export GluingReflectionLaws NfOfRen.
From Loquat.CartesianGlue Require Import SysFaces EvalStage.
Import ListNotations.

(** Close a goal of equal skeletons from one of the type's parts. *)
Ltac skel := unfold ty_subst1, ty_dsubst1 in *;
  repeat rewrite ?shape_of_subst, ?shape_of_ren, ?shape_skel_of_dsubst; assumption.

Theorem glued_reflect_reify s :
  (forall Delta T A rho delta u e, shape_skel s = shape_skel (shape_of T) ->
     glued_ty s Delta T A rho delta -> ne_of Delta u e T ->
     rglued s Delta T u (rreflect A rho delta e)) /\
  (forall Delta T A rho delta u v n t, shape_skel s = shape_skel (shape_of T) ->
     glued_ty s Delta T A rho delta -> glued s Delta T u v ->
     vrel v v -> readback n A rho delta v = Some t -> nf_of Delta T u t).
Proof.
  induction s as [| s1 IH1 s2 IH2 | s1 IH1 s2 IH2 | s1 IH1 | c0 s1 IH1 s2 IH2];
    [| destruct IH1 as [R1 F1], IH2 as [R2 F2] | destruct IH1 as [R1 F1], IH2 as [R2 F2]
     | destruct IH1 as [R1 F1] | destruct IH1 as [R1 F1], IH2 as [R2 F2]];
    split; intros Delta T A rho delta;
    [intros u e Hs G He | intros u v n t Hs G Hu Hv Hr | intros u e Hs G He
    | intros u v n t Hs G Hu Hv Hr | intros u e Hs G He | intros u v n t Hs G Hu Hv Hr
    | intros u e Hs G He | intros u v n t Hs G Hu Hv Hr | intros u e Hs G He
    | intros u v n t Hs G Hu Hv Hr];
    pose proof (glued_ty_base _ _ _ _ _ _ G) as G0;
    destruct T as [| T1 T2 | T1 T2 | T1 t0 t1 | c T1 f B],
      A as [| A1 A2 | A1 A2 | A1 a0 a1 | a A1 g B'];
    destruct G0 as [HT G0]; try contradiction;
    try (destruct n as [| m]; [discriminate |]);
    cbn [shape_of shape_skel] in Hs; try injection Hs as Hs1 Hs2; try injection Hs as Hs1.
  - split; [exact (ne_of_typed _ _ _ _ He) | split; [exact I |]]; intros t Ht; injection Ht as <-.
    exact (NfOf.nf_ne _ _ _ He).
  - pose proof (Hu dvar) as H; rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in H.
    exact (proj2 (proj2 H) t Hr).
  - split; [exact (ne_of_typed _ _ _ _ He) |]; intros xi Delta' Hxi HD b x Hxr Hx n.
    pose proof (glued_ty_fam true _ _ _ _ _ _ _ _ _ _ _ _ _ G Hxi HD Hxr Hx) as GF.
    pose proof (glued_ty_dom true _ _ _ _ _ _ _ _ _ _ _ G Hxi HD) as GD.
    pose proof (proj1 nf_of_ren_all _ _ _ _ He xi Delta' Hxi HD) as He'; cbn [ty_ren] in He'.
    pose proof (glued_typed _ _ _ _ _ Hx) as Hb.
    pose proof (T_app _ _ _ _ _ _ (ne_of_typed _ _ _ _ He') Hb) as Happ.
    destruct n as [| m]; [exact (rglued_ty_bot _ _ _ _ _ _ _ GF Happ) |].
    cbn [vapp rd_ren rreflect].
    destruct (readback m A1 _ _ x) as [b' |] eqn:Er; [| exact (rglued_ty_bot _ _ _ _ _ _ _ GF Happ)].
    assert (Hs2' : shape_skel s2 = shape_skel (shape_of (ty_subst1 b (ty_ren (up_ren xi) T2)))) by skel.
    assert (Hs1' : shape_skel s1 = shape_skel (shape_of (ty_ren xi T1))) by skel.
    exact (R2 _ _ _ _ _ _ _ Hs2' GF
      (no_app _ _ _ _ _ _ _ He' (F1 _ _ _ _ _ _ _ _ _ Hs1' GD Hx Hxr Er))).
  - simpl in Hr; destruct (readback m A2 _ delta _) as [t' |] eqn:Er; [| discriminate].
    injection Hr as <-.
    destruct (wf_pi_inv _ _ _ _ HT) as [HT1 _].
    pose proof (C_cons _ _ _ (wf_ty_wf_ctx _ _ _ HT) HT1) as HD1.
    pose proof (glued_ty_dom true _ _ _ _ _ _ _ _ _ _ _ G (ren_ok_shift _ _) HD1) as GD.
    assert (Hx : glued s1 (T1 :: Delta) (ty_ren S T1) (var 0) (vreflect A1 (renv S rho) delta (var 0))).
    { intros sigma.
      assert (Hs1' : shape_skel s1 = shape_skel (shape_of (ty_dsubst sigma (ty_ren S T1)))) by skel.
      apply (R1 _ _ _ _ _ _ _ Hs1' (glued_ty_dsubst sigma _ _ _ _ _ _ GD)).
      exact (no_var _ _ _ (has_ty_dsubst sigma _ (var 0) _ (T_var _ _ _ _ HD1 (in_here _ _)))). }
    pose proof (vrel_reflect A1 _ _ _ _ (var 0) (erel_renv S _ _ (proj1 G)) (seq_refl delta)) as Hxr.
    pose proof (glued_ty_fam true _ _ _ _ _ _ _ _ _ _ _ _ _ G (ren_ok_shift _ _) HD1 Hxr Hx) as GF.
    rewrite ty_subst1_var0_shift in GF.
    apply NfOf.nf_lam; [exact (glued_typed _ _ _ _ _ Hu) |].
    refine (F2 _ _ _ _ _ _ _ _ _ Hs2 GF _ _ Er).
    + intros sigma; pose proof (Hu sigma) as [_ H].
      pose proof (glued_dsubst sigma _ _ _ _ _ Hx) as Hx'; rewrite ty_dsubst_ren in Hx'.
      pose proof (H S _ (ren_ok_shift _ _) (wf_ctx_dsubst sigma _ HD1) _ _
        (vrel_shift _ _ _ _ Hxr (seq_refl sigma)) Hx' m) as Hs.
      rewrite ty_subst1_var0_shift in Hs; simpl; rewrite tm_dsubst_ren; exact Hs.
    + intros z z' Hz; apply (proj1 (proj2 (proj2 (eval_vrel m)))).
      * apply rrel_ren, Hv, Hz.
      * apply vrel_shift; [exact Hxr | exact Hz].
  - split; [exact (ne_of_typed _ _ _ _ He) | split].
    + exact (R1 _ _ _ _ _ _ _ Hs1 (glued_ty_dom0 false _ _ _ _ _ _ _ _ _ G) (no_fst _ _ _ _ _ He)).
    + intros xi Delta' Hxi HD x Hxr Hx.
      pose proof (proj1 nf_of_ren_all _ _ _ _ He xi Delta' Hxi HD) as He'; cbn [ty_ren] in He'.
      assert (Hs2' : shape_skel s2 =
        shape_skel (shape_of (ty_subst1 (fst (tm_ren xi u)) (ty_ren (up_ren xi) T2)))) by skel.
      exact (R2 _ _ _ _ _ _ _ Hs2'
        (glued_ty_fam false _ _ _ _ _ _ _ _ _ _ _ _ _ G Hxi HD Hxr Hx) (no_snd _ _ _ _ _ He')).
  - simpl in Hr.
    destruct (readback m A1 rho delta _) as [t1 |] eqn:E1; [| discriminate].
    destruct (readback m A2 _ delta _) as [t2 |] eqn:E2; [| discriminate].
    injection Hr as <-.
    pose proof (glued_typed _ _ _ _ _ Hu) as Hu0.
    assert (Ha : glued s1 Delta T1 (fst u) (fun z => vfst (v z)))
      by (intros sigma; exact (proj1 (proj2 (Hu sigma)))).
    assert (Har : vrel (fun z => vfst (v z)) (fun z => vfst (v z)))
      by (intros z z' Hz; apply rrel_fst, Hv, Hz).
    pose proof (F1 _ _ _ _ _ _ _ _ _ Hs1 (glued_ty_dom0 false _ _ _ _ _ _ _ _ _ G) Ha Har E1) as Ht1.
    pose proof (glued_ty_fam0 false _ _ _ _ _ _ _ _ _ _ _ G Har Ha) as G2.
    apply (NfOf.nf_pair _ _ _ _ _ _ Hu0 Ht1).
    assert (Hs2' : shape_skel s2 = shape_skel (shape_of (ty_subst1 (fst u) T2))) by skel.
    refine (F2 _ _ _ _ _ _ _ _ _ Hs2' G2 _ _ E2).
    + intros sigma; destruct (Hu sigma) as (_ & _ & H2).
      pose proof (glued_dsubst sigma _ _ _ _ _ Ha) as Ha'.
      change (tm_dsubst sigma (fst u)) with (fst (tm_dsubst sigma u)) in Ha'.
      rewrite <- (ty_ren_id (ty_dsubst sigma T1)), <- (tm_ren_id (tm_dsubst sigma u)) in Ha'.
      pose proof (H2 _ _ (ren_ok_id _) (wf_ctx_dsubst sigma _ (has_ty_wf_ctx _ _ _ _ Hu0)) _
        (vrel_shift _ _ _ _ Har (seq_refl sigma)) Ha') as Hs.
      rewrite tm_ren_id, ty_ren_up_id in Hs; rewrite ty_dsubst_subst1.
      eapply rglued_req; [| exact Hs].
      apply req_snd; [apply req_sym, rd_ren_id | intros z; apply req_refl].
    + intros z z' Hz; apply rrel_snd; [apply Hv, Hz | apply vrel_shift; [exact Har | exact Hz]].
  - split; [exact (ne_of_typed _ _ _ _ He) |]; intros r n.
    pose proof (ne_of_typed _ _ _ _ He) as He0.
    pose proof (T_papp _ _ _ _ _ _ r He0) as Hp.
    pose proof (glued_ty_at _ _ _ _ _ _ _ _ _ _ r G) as Gr.
    assert (Hsr : shape_skel s1 = shape_skel (shape_of (ty_dsubst1 r T1))) by skel.
    destruct n as [| m]; [exact (rglued_ty_bot _ _ _ _ _ _ _ Gr Hp) |].
    cbn [vpapp rreflect].
    destruct (glued_ty_ends _ _ _ _ _ _ _ _ _ _ G) as [H0 H1].
    destruct r as [| | j].
    + pose proof (H0 m dvar) as H; rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in H.
      exact (rglued_tm_eq _ _ _ _ _ _ Hsr H (E_sym _ _ _ _ _ (E_papp0 _ _ _ _ _ _ He0)) Hp).
    + pose proof (H1 m dvar) as H; rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in H.
      exact (rglued_tm_eq _ _ _ _ _ _ Hsr H (E_sym _ _ _ _ _ (E_papp1 _ _ _ _ _ _ He0)) Hp).
    + exact (R1 _ _ _ _ _ _ _ Hsr Gr (no_papp _ _ _ _ _ _ _ He)).
  - simpl in Hr; destruct (readback m A1 _ _ _) as [t' |] eqn:Er; [| discriminate].
    injection Hr as <-.
    pose proof (glued_typed _ _ _ _ _ Hu) as Hu0.
    apply (NfOf.nf_plam _ _ _ _ _ _ Hu0).
    refine (F1 _ _ _ _ _ _ _ _ _ Hs1 (glued_ty_line _ _ _ _ _ _ _ _ _ _ G) _ _ Er).
    + intros sigma; destruct (Hu (dcomp sigma dshift)) as [_ H].
      specialize (H (sigma 0) m); rewrite ty_dsubst1_dup in H.
      rewrite <- dctx_dshift, dctx_comp; simpl; unfold tm_dshift; rewrite tm_dsubst_comp.
      replace (ty_dsubst sigma T1) with (ty_dsubst (dscons (sigma 0) (dcomp sigma dshift)) T1)
        by (apply ty_dsubst_ext; intros [| i]; reflexivity).
      exact H.
    + intros z z' Hz; rewrite (Hz 0); apply (proj1 (proj2 (proj2 (proj2 (eval_vrel m))))).
      apply Hv, dcomp_seq; [exact Hz | apply seq_refl].
  - destruct (glued_ty_cof _ _ _ _ _ _ _ _ _ _ _ _ _ _ G) as [Hca Hac].
    split; [exact (ne_of_typed _ _ _ _ He) |].
    cbn [rglued rreflect]; rewrite <- (decide_agree _ _ Hca Hac).
    destruct (decide [] c) eqn:Hc.
    + apply (R1 _ _ _ _ _ _ _ Hs1 (glued_ty_part _ _ _ _ _ _ _ _ _ _ _ _ _ _ G Hc)).
      apply (no_conv _ _ _ _ _ _ He (E_refl _ _ _ _ (ne_of_typed _ _ _ _ He))).
      exact (TE_glue_face _ _ _ _ _ _ HT (decide_sound _ _ Hc)).
    + cbn [vunglue].
      assert (Hx : decide [] (csubst delta a) = false) by now rewrite <- (decide_agree _ _ Hca Hac).
      destruct (ccanon_entails _ _ Hca Hac Hx) as [H1 H2].
      apply (R2 _ _ _ _ _ _ _ Hs2 (glued_ty_glue_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ G)).
      refine (no_unglue _ _ _ _ _ _ _ _ He _ H1 H2).
      intros H; rewrite (decide_complete _ _ H) in Hc; discriminate.
  - destruct (glued_ty_cof _ _ _ _ _ _ _ _ _ _ _ _ _ _ G) as [Hca Hac].
    pose proof (glued_typed _ _ _ _ _ Hu) as Hu0.
    cbn [readback] in Hr; rewrite <- (decide_agree _ _ Hca Hac) in Hr.
    destruct (decide [] c) eqn:Hc.
    + assert (Hu1 : glued s1 Delta T1 u v).
      { intros sigma; destruct (Hu sigma) as [_ H]; cbn [ty_dsubst] in H.
        now rewrite (decide_dsubst sigma _ Hc) in H. }
      pose proof (TE_glue_face _ _ _ _ _ _ HT (decide_sound _ _ Hc)) as EG.
      pose proof (F1 _ _ _ _ _ _ _ _ _ Hs1 (glued_ty_part _ _ _ _ _ _ _ _ _ _ _ _ _ _ G Hc) Hu1 Hv Hr)
        as H1.
      exact (nf_conv _ _ _ _ _ _ H1 (E_refl _ _ _ _ (T_conv _ _ _ _ _ Hu0 EG)) (TE_sym _ _ _ _ EG)).
    + assert (Hx : decide [] (csubst delta a) = false) by now rewrite <- (decide_agree _ _ Hca Hac).
      destruct (rbsys _ _) as [sy |] eqn:Es; [| discriminate].
      destruct (readback m B' _ _ _) as [b |] eqn:Eb; [| discriminate].
      injection Hr as <-.
      destruct (ccanon_entails _ _ Hca Hac Hx) as [H1 H2].
      apply (NfOf.nf_glue _ _ _ _ _ _ _ _ _ Hu0); [| exact H1 | exact H2 | |].
      * intros H; rewrite (decide_complete _ _ H) in Hc; discriminate.
      * refine (rbsys_nfsys _ _ _ _ _ _ (faces_proper _) _ Es).
        intros e n He En.
        assert (Hce : decide [] (csubst (face_mgu e) c) = true).
        { apply decide_complete, (Instances.sat_entails _ _ _ (face_mgu_inst e (faces_proper _ _ He))).
          apply (entails_cut _ _ _ (faces_sound _ _ He)), (entails_weaken _ _ Hac).
          intros y [<- | []]; now left. }
        pose proof (glued_ty_dsubst (face_mgu e) _ _ _ _ _ _ G) as Ge; cbn [ty_dsubst] in Ge.
        assert (Hs1' : shape_skel s1 = shape_skel (shape_of (ty_dsubst (face_mgu e) T1))) by skel.
        refine (F1 _ _ _ _ _ _ _ _ _ Hs1' (glued_ty_part _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ge Hce) _
          (vrel_shift _ _ _ _ Hv (seq_refl _)) En).
        intros sigma; destruct (glued_dsubst (face_mgu e) _ _ _ _ _ Hu sigma) as [_ H].
        cbn [ty_dsubst] in H; now rewrite (decide_dsubst sigma _ Hce) in H.
      * assert (Hbase : glued s2 Delta B (unglue c f u)
          (vunglue_at m a rho delta (eval m g rho delta) v)).
        { intros sigma.
          pose proof (glued_ty_dsubst sigma _ _ _ _ _ _ G) as Gs; cbn [ty_dsubst] in Gs.
          destruct (glued_ty_cof _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gs) as [Hca' Hac'].
          pose proof (glued_ty_glue_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gs) as GBs.
          assert (Hs2' : shape_skel s2 = shape_skel (shape_of (ty_dsubst sigma B))) by skel.
          destruct (wf_glue_inv _ _ _ _ _ _ HT) as (_ & _ & Hf).
          pose proof (has_ty_dsubst sigma _ _ _ (T_unglue _ _ _ _ _ _ _ Hf Hu0)) as Hug.
          destruct m as [| m']; [exact (rglued_ty_bot _ _ _ _ _ _ _ GBs Hug) |].
          cbn [vunglue_at]; rewrite <- (decide_agree _ _ Hca' Hac').
          destruct (Hu sigma) as [Hus H]; cbn [ty_dsubst] in H, Hus.
          destruct (decide [] (csubst sigma c)) eqn:Hcs; [| exact H].
          pose proof (glued_ty_equiv _ _ _ _ _ _ _ _ _ _ _ _ _ _ (S m') Gs Hcs) as Heq.
          assert (Hu1 : glued s1 (dctx sigma Delta) (ty_dsubst sigma T1) (tm_dsubst sigma u)
                          (vshift sigma v)).
          { intros tau; destruct (glued_dsubst sigma _ _ _ _ _ Hu tau) as [_ H'].
            cbn [ty_dsubst] in H'; now rewrite (decide_dsubst tau _ Hcs) in H'. }
          pose proof (Heq dvar) as Heq0; rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in Heq0.
          pose proof (rglued_app _ _ _ _ _ _ _ _ _ m' Heq0 (vrel_shift _ _ _ _ Hv (seq_refl _)) Hu1)
            as Happ.
          rewrite ty_subst1_shift in Happ.
          eapply rglued_req.
          { apply rrel_req, (proj1 (proj2 (proj2 (eval_vrel m')))).
            - apply rrel_fst, eval_stage, (proj1 G).
            - apply vrel_shift; [exact Hv | apply seq_refl]. }
          refine (rglued_tm_eq _ _ _ _ _ _ Hs2' Happ _ Hug).
          exact (E_sym _ _ _ _ _ (E_unglue_face _ _ _ _ _ _ _ Hus (decide_sound _ _ Hcs))). }
        refine (F2 _ _ _ _ _ _ _ _ _ Hs2 (glued_ty_glue_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ G) Hbase _ Eb).
        apply (proj1 (proj2 (eval_vrel m))); [exact (proj1 G) | apply seq_refl | | exact Hv].
        apply (proj1 (eval_vrel m)); [exact (proj1 G) | apply seq_refl].
Qed.

Corollary rglued_reflect s Delta T A rho delta u e :
  shape_skel s = shape_skel (shape_of T) -> glued_ty s Delta T A rho delta -> ne_of Delta u e T ->
  rglued s Delta T u (rreflect A rho delta e).
Proof. exact (proj1 (glued_reflect_reify s) Delta T A rho delta u e). Qed.

(** A variable is glued to its reflection at every stage. *)
Corollary glued_reflect_var s Delta T A rho delta k :
  shape_skel s = shape_skel (shape_of T) -> glued_ty s Delta T A rho delta ->
  has_ty [] Delta (var k) T -> glued s Delta T (var k) (vreflect A rho delta (var k)).
Proof.
  intros Hs G Hk sigma.
  assert (Hs' : shape_skel s = shape_skel (shape_of (ty_dsubst sigma T))) by skel.
  apply (rglued_reflect _ _ _ _ _ _ _ _ Hs' (glued_ty_dsubst sigma _ _ _ _ _ _ G)).
  exact (no_var _ _ _ (has_ty_dsubst sigma _ (var k) _ Hk)).
Qed.

Corollary glued_reify s Delta T A rho delta u v n t :
  shape_skel s = shape_skel (shape_of T) -> glued_ty s Delta T A rho delta ->
  glued s Delta T u v -> vrel v v -> readback n A rho delta v = Some t -> nf_of Delta T u t.
Proof. exact (proj2 (glued_reflect_reify s) Delta T A rho delta u v n t). Qed.

(** * Examples *)

(** [true], glued to its value, is related to its readback. *)
Example glued_reify_true : nf_of [] TBool ttrue ttrue.
Proof.
  apply (glued_reify SBool [] TBool TBool (fun _ => vtrue) dvar ttrue vtrue 1 ttrue);
    [reflexivity | exact glued_ty_bool | exact glued_true | apply vrel_nf | reflexivity].
Qed.
