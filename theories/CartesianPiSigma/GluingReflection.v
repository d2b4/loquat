(** Reflection and reification for C1c's gluing relation (Gluing.v), at
    a glued type (GluingTypes.v): a typed term is glued to its own
    reflection at the type's closure, and a term glued to a regular
    value equals the value's readback at the closure, whenever the
    readback is defined. The two are proved together, by induction on
    the shape: reflection at Π reads back its argument, and reification
    at Π reflects the bound variable. A glued type equals its readback,
    whenever defined, by reflection of the bound variable at Π and Σ
    and reification of the endpoints at path types.

    Source: Written here, following C1b's GluingReflection.v
    (CartesianPaths), whose [rglue_reflect], [glue_reflect] and
    [glue_reify] these extend with Π and Σ, after Hu, Jang and Pientka,
    Normalization by evaluation for modal dependent type theory, JFP
    33, 2023, §7.3.2 (Theorem 7.2, realizability, p. 34). Departures:
    the relation is partial (Gluing.v), so reification concludes only
    for a readback defined at its fuel, and reflection of a neutral
    reads back its argument at the fuel of the application.

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.GluingTypes, CartesianPiSigma.EvalStageExt,
    CartesianPiSigma.Reflection, CartesianPiSigma.Presupposition,
    CartesianPiSigma.Functionality, CartesianPiSigma.Renaming,
    CartesianPiSigma.DimStability, CartesianPiSigma.ContextLaws,
    CartesianPiSigma.SyntaxLaws, CartesianPiSigma.SubstLaws,
    CartesianPiSigma.ReadingLaws, CartesianInterval.Stages, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stages.
From Loquat.CartesianPiSigma Require Export GluingTypes.
From Loquat.CartesianPiSigma Require Import EvalStageExt Reflection Presupposition
  Functionality Renaming DimStability ContextLaws SyntaxLaws SubstLaws ReadingLaws.
Import ListNotations.

(** * Reflection and reification *)

Lemma glue_of_reflect s :
  (forall Delta T A rho delta e, glue_ty s Delta T A rho delta -> has_ty [] Delta e T ->
     rglue s Delta T e (rreflect A rho delta e)) ->
  forall Delta T A rho delta e, glue_ty s Delta T A rho delta -> has_ty [] Delta e T ->
  glue s Delta T e (vreflect A rho delta e).
Proof.
  intros R Delta T A rho delta e G He sigma.
  exact (R _ _ _ _ _ _ (glue_ty_dsubst sigma _ _ _ _ _ _ G) (has_ty_dsubst sigma _ _ _ He)).
Qed.

Theorem glue_reflect_reify s :
  (forall Delta T A rho delta e, glue_ty s Delta T A rho delta -> has_ty [] Delta e T ->
     rglue s Delta T e (rreflect A rho delta e)) /\
  (forall Delta T A rho delta u v n t, glue_ty s Delta T A rho delta -> glue s Delta T u v ->
     vrel v v -> readback n A rho delta v = Some t -> tm_eq [] Delta u t T).
Proof.
  induction s as [| s1 IH1 s2 IH2 | s1 IH1 s2 IH2 | s1 IH1];
    [| destruct IH1 as [R1 F1], IH2 as [R2 F2] .. | destruct IH1 as [R1 F1]];
    split; intros Delta T A rho delta;
    [intros e G He | intros u v n t G Hu Hv Hr | intros e G He | intros u v n t G Hu Hv Hr
    | intros e G He | intros u v n t G Hu Hv Hr | intros e G He | intros u v n t G Hu Hv Hr];
    pose proof (glue_ty_base _ _ _ _ _ _ G) as G0;
    destruct T as [| T1 T2 | T1 T2 | T1 t0 t1], A as [| A1 A2 | A1 A2 | A1 a0 a1];
    destruct G0 as [HT G0]; try contradiction;
    try (destruct n as [| m]; [discriminate |]).
  (* bool *)
  - split; [exact He | split; [exact I |]]; intros t Ht; injection Ht as <-.
    exact (E_refl _ _ _ _ He).
  - pose proof (Hu dvar) as H; rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in H.
    exact (proj2 (proj2 H) t Hr).
  (* Π *)
  - split; [exact He |]; intros xi Delta' Hxi HD b x Hxr Hx n.
    pose proof (glue_ty_fam true _ _ _ _ _ _ _ _ _ _ _ _ _ G Hxi HD Hxr Hx) as GF.
    pose proof (glue_ty_dom true _ _ _ _ _ _ _ _ _ _ _ G Hxi HD) as GD.
    pose proof (has_ty_ren _ _ _ _ _ _ Hxi HD He) as He'; simpl in He'.
    pose proof (glue_typed _ _ _ _ _ Hx) as Hb.
    pose proof (R2 _ _ _ _ _ _ GF (T_app _ _ _ _ _ _ He' Hb)) as Href.
    destruct n as [| m]; simpl; [exact (rglue_le _ _ _ _ RBot _ I Href) |].
    destruct (readback m A1 _ delta x) as [u' |] eqn:Er; [| exact (rglue_le _ _ _ _ RBot _ I Href)].
    pose proof (F1 _ _ _ _ _ _ _ _ _ GD Hx Hxr Er) as Hbu.
    destruct (wf_pi_inv _ _ _ _ (has_ty_wf_ty _ _ _ _ He')) as [_ HB].
    pose proof (ty_eq_subst1_arg _ _ _ _ _ _ HD HB Hb Hbu) as EqT.
    pose proof (proj2 (tm_eq_has_ty _ _ _ _ _ Hbu)) as Hu'.
    pose proof (T_conv _ _ _ _ _ (T_app _ _ _ _ _ _ He' Hu') (TE_sym _ _ _ _ EqT)) as Happ.
    apply (rglue_tm_eq _ _ _ _ _ _ (R2 _ _ _ _ _ _ GF Happ)); [| exact (T_app _ _ _ _ _ _ He' Hb)].
    refine (E_conv _ _ _ _ _ _ (E_app _ _ _ _ _ _ _ _ (E_refl _ _ _ _ He') (E_sym _ _ _ _ _ Hbu))
      (TE_sym _ _ _ _ EqT)).
  - simpl in Hr; destruct (readback m A2 _ delta _) as [t' |] eqn:Er; [| discriminate].
    injection Hr as <-.
    destruct (wf_pi_inv _ _ _ _ HT) as [HT1 _].
    pose proof (C_cons _ _ _ (wf_ty_wf_ctx _ _ _ HT) HT1) as HD1.
    pose proof (glue_ty_dom true _ _ _ _ _ _ _ _ _ _ _ G (ren_ok_shift _ _) HD1) as GD.
    pose proof (glue_of_reflect _ R1 _ _ _ _ _ (var 0) GD (T_var _ _ _ _ HD1 (in_here _ _))) as Hx.
    pose proof (vrel_reflect A1 _ _ _ _ (var 0) (erel_renv S _ _ (proj1 G)) (seq_refl delta)) as Hxr.
    pose proof (glue_ty_fam true _ _ _ _ _ _ _ _ _ _ _ _ _ G (ren_ok_shift _ _) HD1 Hxr Hx) as GF.
    rewrite ty_subst1_var0_shift in GF.
    refine (E_trans _ _ _ _ _ _ (E_lam_eta _ _ _ _ _ (glue_typed _ _ _ _ _ Hu))
      (E_lam _ _ _ _ _ _ HT1 (F2 _ _ _ _ _ _ _ _ _ GF _ _ Er))).
    + intros sigma; pose proof (Hu sigma) as [_ H].
      pose proof (glue_dsubst sigma _ _ _ _ _ Hx) as Hx'; rewrite ty_dsubst_ren in Hx'.
      pose proof (H S _ (ren_ok_shift _ _) (wf_ctx_dsubst sigma _ HD1) _ _
        (vrel_shift _ _ _ _ Hxr (seq_refl sigma)) Hx' m) as Hs.
      rewrite ty_subst1_var0_shift in Hs; simpl; rewrite tm_dsubst_ren; exact Hs.
    + intros z z' Hz; apply (proj1 (proj2 (eval_vrel m))).
      * apply rrel_ren, Hv, Hz.
      * apply vrel_shift; [exact Hxr | exact Hz].
  (* Σ *)
  - split; [exact He | split].
    + exact (R1 _ _ _ _ _ _ (glue_ty_dom0 false _ _ _ _ _ _ _ _ _ G) (T_fst _ _ _ _ _ He)).
    + intros xi Delta' Hxi HD x Hxr Hx.
      exact (R2 _ _ _ _ _ _ (glue_ty_fam false _ _ _ _ _ _ _ _ _ _ _ _ _ G Hxi HD Hxr Hx)
        (T_snd _ _ _ _ _ (has_ty_ren _ _ _ _ _ _ Hxi HD He))).
  - simpl in Hr.
    destruct (readback m A1 rho delta _) as [t1 |] eqn:E1; [| discriminate].
    destruct (readback m A2 _ delta _) as [t2 |] eqn:E2; [| discriminate].
    injection Hr as <-.
    destruct (wf_sigma_inv _ _ _ _ HT) as [HT1 HT2].
    pose proof (glue_typed _ _ _ _ _ Hu) as Hu0.
    assert (Ha : glue s1 Delta T1 (fst u) (fun z => vfst (v z)))
      by (intros sigma; exact (proj1 (proj2 (Hu sigma)))).
    assert (Har : vrel (fun z => vfst (v z)) (fun z => vfst (v z)))
      by (intros z z' Hz; apply rrel_fst, Hv, Hz).
    pose proof (F1 _ _ _ _ _ _ _ _ _ (glue_ty_dom0 false _ _ _ _ _ _ _ _ _ G) Ha Har E1) as Ht1.
    pose proof (glue_ty_fam0 false _ _ _ _ _ _ _ _ _ _ _ G Har Ha) as G2.
    refine (E_trans _ _ _ _ _ _ (E_pair_eta _ _ _ _ _ Hu0)
      (E_pair _ _ _ _ _ _ _ _ HT1 HT2 Ht1 (F2 _ _ _ _ _ _ _ _ _ G2 _ _ E2))).
    + intros sigma; destruct (Hu sigma) as (_ & _ & H2).
      pose proof (glue_dsubst sigma _ _ _ _ _ Ha) as Ha'.
      change (tm_dsubst sigma (fst u)) with (fst (tm_dsubst sigma u)) in Ha'.
      rewrite <- (ty_ren_id (ty_dsubst sigma T1)), <- (tm_ren_id (tm_dsubst sigma u)) in Ha'.
      pose proof (H2 _ _ (ren_ok_id _) (wf_ctx_dsubst sigma _ (has_ty_wf_ctx _ _ _ _ Hu0)) _
        (vrel_shift _ _ _ _ Har (seq_refl sigma)) Ha') as Hs.
      rewrite tm_ren_id, ty_ren_up_id in Hs; rewrite ty_dsubst_subst1.
      eapply rglue_req; [| exact Hs].
      apply req_snd; [apply req_sym, rd_ren_id | intros z; apply req_refl].
    + intros z z' Hz; apply rrel_snd; [apply Hv, Hz | apply vrel_shift; [exact Har | exact Hz]].
  (* paths *)
  - split; [exact He |]; intros r n.
    pose proof (T_papp _ _ _ _ _ _ r He) as Hp.
    pose proof (R1 _ _ _ _ _ _ (glue_ty_at _ _ _ _ _ _ _ _ _ _ r G) Hp) as Href.
    destruct n as [| m]; simpl; [exact (rglue_le _ _ _ _ RBot _ I Href) |].
    destruct (glue_ty_ends _ _ _ _ _ _ _ _ _ _ G) as [H0 H1].
    destruct r as [| | j]; [| | exact Href].
    + pose proof (H0 m dvar) as H; rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in H.
      exact (rglue_tm_eq _ _ _ _ _ _ H (E_sym _ _ _ _ _ (E_papp0 _ _ _ _ _ _ He)) Hp).
    + pose proof (H1 m dvar) as H; rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in H.
      exact (rglue_tm_eq _ _ _ _ _ _ H (E_sym _ _ _ _ _ (E_papp1 _ _ _ _ _ _ He)) Hp).
  - simpl in Hr; destruct (readback m A1 _ _ _) as [t' |] eqn:Er; [| discriminate].
    injection Hr as <-.
    pose proof (glue_typed _ _ _ _ _ Hu) as Hu0.
    refine (E_trans _ _ _ _ _ _ (E_path_eta _ _ _ _ _ _ Hu0)
      (E_plam _ _ _ _ _ _ _ (path_eta_typed _ _ _ _ _ Hu0)
        (F1 _ _ _ _ _ _ _ _ _ (glue_ty_line _ _ _ _ _ _ _ _ _ _ G) _ _ Er))).
    + intros sigma; destruct (Hu (dcomp sigma dshift)) as [_ H].
      specialize (H (sigma 0) m); rewrite ty_dsubst1_dup in H.
      rewrite <- dctx_dshift, dctx_comp; simpl; unfold tm_dshift; rewrite tm_dsubst_comp.
      replace (ty_dsubst sigma T1) with (ty_dsubst (dscons (sigma 0) (dcomp sigma dshift)) T1)
        by (apply ty_dsubst_ext; intros [| i]; reflexivity).
      exact H.
    + intros z z' Hz; rewrite (Hz 0); apply (proj1 (proj2 (proj2 (eval_vrel m)))).
      apply Hv, dcomp_seq; [exact Hz | apply seq_refl].
Qed.

Corollary rglue_reflect s Delta T A rho delta e :
  glue_ty s Delta T A rho delta -> has_ty [] Delta e T ->
  rglue s Delta T e (rreflect A rho delta e).
Proof. exact (proj1 (glue_reflect_reify s) Delta T A rho delta e). Qed.

Corollary glue_reflect s Delta T A rho delta e :
  glue_ty s Delta T A rho delta -> has_ty [] Delta e T ->
  glue s Delta T e (vreflect A rho delta e).
Proof. exact (glue_of_reflect s (proj1 (glue_reflect_reify s)) Delta T A rho delta e). Qed.

Corollary glue_reify s Delta T A rho delta u v n t :
  glue_ty s Delta T A rho delta -> glue s Delta T u v -> vrel v v ->
  readback n A rho delta v = Some t -> tm_eq [] Delta u t T.
Proof. exact (proj2 (glue_reflect_reify s) Delta T A rho delta u v n t). Qed.

(** * Reification of types *)

(** A glued type's readback is equal to it: at Π and Σ the family is
    read back under its domain's variable reflected, which is glued. *)
Theorem glue_reify_ty s : forall Delta T A rho delta n T',
  glue_ty s Delta T A rho delta -> readback_ty n A rho delta = Some T' -> ty_eq [] Delta T T'.
Proof.
  induction s as [| s1 IH1 s2 IH2 | s1 IH1 s2 IH2 | s1 IH1];
    intros Delta T A rho delta n T' G Hr;
    pose proof (glue_ty_base _ _ _ _ _ _ G) as G0;
    destruct T as [| T1 T2 | T1 T2 | T1 t0 t1], A as [| A1 A2 | A1 A2 | A1 a0 a1];
    destruct G0 as [HT G0]; try contradiction;
    destruct n as [| m]; simpl in Hr; try discriminate.
  (* bool *)
  1: injection Hr as <-; exact (TE_refl _ _ _ HT).
  (* Π and Σ *)
  1, 2: destruct (readback_ty m A1 rho delta) as [A1' |] eqn:E1; [| discriminate];
    destruct (readback_ty m A2 _ delta) as [A2' |] eqn:E2; [| discriminate];
    injection Hr as <-;
    pose proof (glue_ty_wf_ctx _ _ _ _ _ _ G) as HD.
  1: pose proof (glue_ty_dom0 true _ _ _ _ _ _ _ _ _ G) as GD.
  2: pose proof (glue_ty_dom0 false _ _ _ _ _ _ _ _ _ G) as GD.
  1, 2: pose proof (rglue_ty_wf _ _ _ _ _ _ (glue_ty_base _ _ _ _ _ _ GD)) as HT1;
    pose proof (C_cons _ _ _ HD HT1) as HD';
    pose proof (vrel_reflect A1 _ _ delta delta (var 0) (erel_renv S _ _ (proj1 G)) (seq_refl _))
      as Hxr.
  1: pose proof (glue_ty_dom true _ _ _ _ _ _ _ _ _ _ _ G (ren_ok_shift _ _) HD') as GS.
  2: pose proof (glue_ty_dom false _ _ _ _ _ _ _ _ _ _ _ G (ren_ok_shift _ _) HD') as GS.
  1, 2: pose proof (glue_reflect _ _ _ _ _ _ (var 0) GS
      (T_var _ _ _ _ HD' (in_here _ _))) as Hx.
  1: pose proof (glue_ty_fam true _ _ _ _ _ _ _ _ _ _ _ _ _ G (ren_ok_shift _ _) HD' Hxr Hx) as GF.
  2: pose proof (glue_ty_fam false _ _ _ _ _ _ _ _ _ _ _ _ _ G (ren_ok_shift _ _) HD' Hxr Hx) as GF.
  1, 2: rewrite ty_subst1_var0_shift in GF.
  1: apply TE_pi.
  4: apply TE_sigma.
  1, 4: exact HT1.
  1, 3: exact (IH1 _ _ _ _ _ _ _ GD E1).
  1, 2: exact (IH2 _ _ _ _ _ _ _ GF E2).
  (* paths *)
  destruct (readback_ty m A1 _ _) as [A1' |] eqn:E1; [| discriminate].
  destruct (readback m A1 rho (dscons d0 delta) _) as [u0 |] eqn:E2; [| discriminate].
  destruct (readback m A1 rho (dscons d1 delta) _) as [u1 |] eqn:E3; [| discriminate].
  injection Hr as <-.
  destruct (glue_ty_ends _ _ _ _ _ _ _ _ _ _ G) as [H0 H1].
  pose proof (fun a => proj1 (eval_vrel m) a rho rho delta delta (proj1 G) (seq_refl _)) as Hv.
  apply TE_path.
  - exact (IH1 _ _ _ _ _ _ _ (glue_ty_line _ _ _ _ _ _ _ _ _ _ G) E1).
  - exact (glue_reify _ _ _ _ _ _ _ _ _ _ (glue_ty_at _ _ _ _ _ _ _ _ _ _ d0 G) (H0 m) (Hv _) E2).
  - exact (glue_reify _ _ _ _ _ _ _ _ _ _ (glue_ty_at _ _ _ _ _ _ _ _ _ _ d1 G) (H1 m) (Hv _) E3).
Qed.
