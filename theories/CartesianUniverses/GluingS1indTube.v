(** GluingS1indCom.v's premises along the tube of a stuck composition in the circle, from the
    motive of the induction on [gs1] (GluingS1indIh.v's [s1ind_ih]) at the tube, at each point
    where the cofibration holds: the tube's [s1ind] glued at the motive's closure at the
    environment extended by the tube there ([gl_s1tube_motive]), under GluingS1indExt.v's
    [genv_stuck_tube], at one level over the points; so glued at [TT] under [s1ind_comt]'s
    environment to the [s1ind] that [s1ind_comt] reads along the tube ([gl_s1tube], the premise
    [GT]) by NbeS1indTubeVar.v's [s1tube_teq] and [s1tube_var]; and tied to it ([gtie_s1tube],
    the premise [YT]), by the tie of the [s1ind] of the variable under the extended
    substitution moved along the same relation. Its type is the composition's line at the
    point, by FillTyping.v's [fill_tube] ([s1tube_ty]). Part (n4d7b3d2c2) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here, after C4's GluingS1indBase.v, at the tube's points, and C3's
    GluingS1indHcomCase.v ([rglued_s1ind_comt_tube_ih], CartesianCircle).

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianInterval Require Import Decision InstanceLaws.
From Loquat.CartesianUniverses Require Export GluingS1indBase.
From Loquat.CartesianUniverses Require Import NbeS1indTubeVar NbeGlueCodes Presupposition NbeSbS1 SysLaws GluingTieUnglue.
Import ListNotations.

Section Tube.

Variables (phi : list cof) (Gamma : list ty) (C : ty) (b0 l0 : tm) (tau : nat -> tm) (delta : stage)
  (Delta : list ty) (u : tm) (X : comp) (rho : cenv) (r r' : dim) (a : cof) (t b : tm).
Hypotheses (HC : wf_ty phi (TS1 :: Gamma) C) (IC : gsem_ty phi (TS1 :: Gamma) C)
  (Tb : has_ty phi Gamma b0 (ty_subst1 tbase C))
  (Tl : has_ty (cshift_ctx phi) (dshift_ctx Gamma) l0 (ty_subst1 (tloop (dvar 0)) (ty_dshift C)))
  (Tl0 : tm_eq phi Gamma (tm_dsubst1 d0 l0) b0 (ty_subst1 tbase C))
  (Tl1 : tm_eq phi Gamma (tm_dsubst1 d1 l0) b0 (ty_subst1 tbase C))
  (Hg : genv phi Gamma Delta tau rho delta)
  (RX : creg X) (Hc : chcom X r r' a) (Y : gtie Delta TS1 u X)
  (Ha : decide [] a = false) (Hu : tm_eq [] Delta u (com TS1 r r' a t b) TS1)
  (HK : kan_ok [] Delta TS1 r r' a t b)
  (Ht : forall theta, decide [] (csubst theta (cshift a)) = true ->
     gs1 (dctx theta (dshift_ctx Delta)) (tm_dsubst theta t) (comp_shift theta (chtube X)))
  (IH : forall theta, decide [] (csubst theta (cshift a)) = true ->
     s1ind_ih phi Gamma C b0 l0 (dctx theta (dshift_ctx Delta)) (tm_dsubst theta t) (comp_shift theta (chtube X))).

Local Notation d := (dcomp dvar delta).
Local Notation zeta := (dcomp dshift (dcomp dvar delta)).
Local Notation wb := (comp_shift dvar (ceval b0 rho delta)).
Local Notation wl := (comp_shift dvar (ceval (plam l0) rho delta)).
Local Notation env := (cs1env X wb wl (cenv_shift dvar rho)).
Local Notation tube := (papp (var 1) (dvar 0)).
Local Notation TT := (ty_subst (scons tube (s1sub tube zeta var)) (ty_ren (up_ren (fun k => 3 + k)) (ty_dsubst zeta C))).
Local Notation Tt := (s1ind (ty_dshift (ty_ren (up_ren (fun k => 4 + k)) (ty_dsubst d C))) (tm_dshift (var 2))
  (tm_dsubst (dup dshift) (papp (var 3) (dvar 0))) tube).
Local Notation Bv := (s1ind (ty_ren (up_ren S) C) (tm_ren S b0) (tm_ren S l0) (var 0)).
Local Notation C0 := (ty_subst (up tau) (ty_dsubst delta C)).
Local Notation b0' := (tm_subst tau (tm_dsubst delta b0)).
Local Notation l0' := (tm_subst (dlift tau) (tm_dsubst (dup delta) l0)).
Local Notation A' := (ty_subst1 (fill TS1 r a t b) (ty_dshift C0)).
Local Notation ti := (s1ind (ty_dshift C0) (tm_dshift b0') (tm_dsubst (dup dshift) l0') t).

(** The glued substitution extended by the tube at the point [x] of the stage [s], and the
    environment it moves to. *)
Local Notation Eo s x := (ccons (comp_shift (dscons x s) (chtube X)) (cenv_ren (fun k => k) (cenv_shift s%function rho))).
Local Notation Et s x := (ccons (comp_shift (dscons x s) (chtube X)) (cenv_shift s%function rho)).
Local Notation taus s := (fun n => tm_ren (fun k => k) (tm_dsubst s (tau n))).
Local Notation ts s x := (tm_dsubst (dscons x s) t).
Local Notation ci s x := (s1ind (ty_dsubst s C0) (tm_dsubst s b0') (tm_dsubst (dup s) l0') (ts s x)).

Let G : cereg rho := proj1 (proj2 (proj2 (proj2 Hg))).
Let Rt : creg (chtube X) := proj1 (creg_tube_base _ RX).

Lemma ceenv_s1tube s x : ceenv (Eo s x) (Et s x).
Proof. intros [| k]; [apply comp_eq_refl | apply comp_eq_ren_id]. Qed.

(** * Glued at the motive's closure *)

(** At each point of the tube where the cofibration holds, the motive at the tube there glues
    the tube's [s1ind] to the [s1ind] of the variable at the environment extended by the
    tube, at one level. *)
Theorem gl_s1tube_motive : exists k, forall s x, Semantics.sat s a ->
  gl_one k C (Et s x) (dcomp s delta) (dctx s Delta) (ty_subst1 (ts s x) (ty_dsubst s C0)) (ci s x)
    (ceval Bv (Et s x) (dcomp s delta)).
Proof.
  destruct IC as (k & IC'); exists k; intros s x Hsa.
  pose proof (genv_stuck_tube phi Gamma Delta tau rho delta u X r r' a t b Hg RX Hc Y Ha Hu HK Ht s x Hsa) as Hs.
  pose proof (proj1 (proj2 (proj2 (proj2 Hs)))) as GE.
  pose proof (cereg_ccons _ _ (creg_shift (dscons x s) _ Rt) (cereg_shift s _ G)) as Gt.
  destruct (IC' _ _ _ _ Hs dvar) as (P & E & D & _).
  assert (D1 : glu k C (Eo s x) (dcomp s delta) P E)
    by exact (glu_ext _ _ _ _ _ _ _ _ (cereg_shift _ _ GE) GE (ceenv_shift_dvar _ GE) (dcomp_id_l _) D).
  exists P, E; split; [exact (glu_ext _ _ _ _ _ _ _ _ GE Gt (ceenv_s1tube s x) (seq_refl _) D1) |].
  assert (Hd : decide [] (csubst (dscons x s) (cshift a)) = true)
    by (apply (proj2 (decide_csubst _ _)), (proj2 (Semantics.sat_cshift _ _)); exact Hsa).
  pose proof (IH _ Hd) as IH1; rewrite dctx_dscons_dshift in IH1.
  pose proof (IH1 _ _ _ Hs k P E D1) as R.
  refine (glu_tm_comp _ _ _ _ _ _ _ _ _ _ _ D1 GE (creg_eval _ _ _ Gt) (comp_eq_eval _ _ _ _ _ (ceenv_s1tube s x) (seq_refl _)) _).
  rewrite s1ind_later_ty, s1ind_later_tm, s1ind_later_loop; exact R.
Qed.

(** * At [s1ind_comt]'s environment *)

(** The tube's type at a point where the cofibration holds, the composition's line there. *)
Lemma s1tube_ty s x : Semantics.sat s a ->
  ty_eq [] (dctx s Delta) (ty_subst1 (ts s x) (ty_dsubst s C0)) (ty_dsubst (dscons x s) A').
Proof.
  intros Hsa; pose proof (has_ty_wf_ctx _ _ _ _ Tb) as HG.
  pose proof (genv_wf_ty _ _ _ _ _ _ Hg _ (W_sigma _ _ _ _ (W_s1 _ _ HG) HC)) as HS.
  cbn [ty_dsubst ty_subst] in HS; destruct (wf_sigma_inv _ _ _ _ HS) as (_ & WC0).
  pose proof (wf_ty_dsubst s _ _ WC0) as WC1; cbn [dctx map ty_dsubst] in WC1.
  pose proof (tm_eq_inst _ _ _ _ _ (dscons x s) (fill_tube [] Delta TS1 r r' a t b HK)) as F.
  rewrite dctx_dscons_dshift in F.
  assert (Hi : Instances.sat (dscons x s) (cshift a :: cshift_ctx []))
    by (intros c [<- | []]; apply sat_entails_nil, (proj2 (Semantics.sat_cshift _ _)); exact Hsa).
  specialize (F Hi); cbn [ty_dsubst] in F.
  rewrite ty_dsubst_subst1.
  replace (ty_dsubst (dscons x s) (ty_dshift C0)) with (ty_dsubst s C0)
    by (unfold ty_dshift; rewrite ty_dsubst_comp; apply ty_dsubst_ext; intros n; reflexivity).
  exact (ty_eq_subst1_both _ _ _ _ _ _ _ (TE_refl _ _ _ WC1) (E_sym _ _ _ _ _ F)).
Qed.

(** The tube's [s1ind] at the point. *)
Lemma s1tube_tm s x : tm_dsubst (dscons x s) ti = ci s x.
Proof.
  cbn [tm_dsubst]; unfold ty_dshift, tm_dshift; rewrite ty_dsubst_comp, !tm_dsubst_comp.
  f_equal; first [apply ty_dsubst_ext | apply tm_dsubst_ext]; intros [| n]; reflexivity.
Qed.

Let Tp : has_ty phi Gamma (plam l0) (TPath (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) b0 b0) :=
  s1ind_loop_path _ _ _ _ _ HC Tl Tl0 Tl1.
Let Hs : Instances.sat delta phi := proj1 Hg.
Let HD : wf_ctx [] Delta := proj1 (proj2 (proj2 Hg)).
Let Hp : csub_per Gamma delta var rho var rho := proj1 (proj2 (proj2 (proj2 (proj2 Hg)))).
Let PS : s1parts X r a (chtube X) (chbase X) a := stuck_self Delta u X r r' a HD RX Hc Y.
Let E1 : cereg env :=
  cereg_cs1env _ _ _ _ RX (creg_shift _ _ (creg_eval _ _ _ G)) (creg_shift _ _ (creg_eval _ _ _ G)) (cereg_shift _ _ G).

(** The tube's [s1ind] glued at [TT] to the [s1ind] that [s1ind_comt] reads along the tube,
    at each point where the cofibration holds, at one level: GluingS1indCom.v's [GT]. *)
Theorem gl_s1tube : exists k, forall s x, Semantics.sat (dcomp s dvar) a ->
  gl_one k TT (cenv_shift s env) (dscons x (dcomp s dvar)) (dctx s Delta) (ty_dsubst (dscons x s) A')
    (tm_dsubst (dscons x s) ti) (ctube Tt env dvar s x).
Proof.
  destruct gl_s1tube_motive as (k1 & H1).
  destruct (s1tube_teq phi Gamma delta rho C b0 l0 X r a Hs G Hp HC Tb Tp RX PS) as (k2 & K).
  exists (max k1 k2); intros s x Hsa.
  assert (Hsa' : Semantics.sat s a) by exact Hsa.
  pose proof (cereg_shift s _ E1) as Es.
  pose proof (cereg_ccons _ _ (creg_shift (dscons x s) _ Rt) (cereg_shift s _ G)) as Gt.
  pose proof (s1tube_var phi Gamma delta rho C b0 l0 X r a Hs G Hp HC Tb Tp RX PS s x Hsa) as P.
  destruct (H1 s x Hsa') as (P1 & E & D & He).
  assert (H2 : gl_one (max k1 k2) C (Et s x) (dcomp s delta) (dctx s Delta) (ty_subst1 (ts s x) (ty_dsubst s C0))
    (ci s x) (ceval Bv (Et s x) (dcomp s delta)))
    by (exists P1, E; split; [exact (glu_cumu _ _ _ _ _ _ _ (Nat.le_max_l _ _) D) | exact He]).
  pose proof (gl_one_model _ _ _ _ _ _ _ _ _ _ _ _ Gt Es
    (cteq_cumu _ _ _ _ _ _ _ _ (Nat.le_max_r _ _) (K s x Hsa)) P H2) as (P3 & E3 & D3 & He3).
  rewrite <- s1tube_tm in He3.
  exact (gl_one_conv _ _ _ _ _ _ _ _ _ _ Es (ex_intro _ P3 (ex_intro _ E3 (conj D3 He3))) (s1tube_ty s x Hsa')
    (Typing.E_refl _ _ _ _ (glu_tm_typed _ _ _ _ _ _ _ D3 _ _ _ _ He3))).
Qed.

(** The tube's [s1ind] tied there to the [s1ind] that [s1ind_comt] reads along the tube:
    GluingS1indCom.v's [YT]. *)
Theorem gtie_s1tube s x : Semantics.sat (dcomp s dvar) a ->
  gtie (dctx s Delta) (ty_dsubst (dscons x s) A') (tm_dsubst (dscons x s) ti) (ctube Tt env dvar s x).
Proof.
  intros Hsa; assert (Hsa' : Semantics.sat s a) by exact Hsa.
  pose proof (genv_stuck_tube phi Gamma Delta tau rho delta u X r r' a t b Hg RX Hc Y Ha Hu HK Ht s x Hsa') as Hs0.
  pose proof (genv_tm_tie _ _ _ _ _ _ _ _ (s1base_typed phi Gamma C b0 l0 HC Tb Tl Tl0 Tl1) Hs0) as Y0.
  pose proof (genv_ty_rel _ _ _ _ _ _ _ HC Hs0) as Q0.
  pose proof (proj1 (proj2 (proj2 (proj2 Hs0)))) as GE.
  pose proof (cereg_shift s _ E1) as Es.
  pose proof (cereg_ccons _ _ (creg_shift (dscons x s) _ Rt) (cereg_shift s _ G)) as Gt.
  (* The type and the term at the point. *)
  assert (ET : ty_subst (scons (ts s x) (taus s)) (ty_dsubst (dcomp s delta) C) = ty_subst1 (ts s x) (ty_dsubst s C0)).
  { rewrite s1ind_later_ty; unfold ty_subst1; rewrite ty_subst_comp.
    apply ty_subst_ext; intros [| n]; [reflexivity |].
    cbn; rewrite tm_subst_ren, <- (tm_subst_id (tm_ren _ _)) at 1; apply tm_subst_ext; intros m; reflexivity. }
  assert (Etm : tm_subst (scons (ts s x) (taus s)) (tm_dsubst (dcomp s delta) Bv) = ci s x).
  { rewrite s1ind_later_ty, s1ind_later_tm, s1ind_later_loop; cbn [tm_dsubst tm_subst]; f_equal.
    - rewrite ty_dsubst_ren, ty_subst_ren; apply ty_subst_ext; intros [| n]; reflexivity.
    - rewrite tm_dsubst_ren, tm_subst_ren; reflexivity.
    - rewrite tm_dsubst_ren, tm_subst_ren; reflexivity. }
  rewrite ET in Y0, Q0; rewrite Etm in Y0.
  (* Moved to the environment extended by the tube, and along the model. *)
  apply (gtie_ext _ _ _ _ _ (creg_eval _ _ _ Gt) (comp_eq_eval _ _ _ _ _ (ceenv_s1tube s x) (seq_refl _))) in Y0.
  apply (gty_rel_eenv _ _ _ _ _ _ _ GE Gt (ceenv_s1tube s x) (seq_refl _)) in Q0.
  destruct (s1tube_teq phi Gamma delta rho C b0 l0 X r a Hs G Hp HC Tb Tp RX PS) as (k & K).
  pose proof (s1tube_var phi Gamma delta rho C b0 l0 X r a Hs G Hp HC Tb Tp RX PS s x Hsa) as P.
  apply (proj2 (cper_teq _ _ _ _ _ _ _ _ _ Gt Es (K s x Hsa))) in P.
  rewrite s1tube_tm; exact (gtie_ty _ _ _ _ _ (s1tube_ty s x Hsa') (gtie_along _ _ _ _ _ _ _ _ Gt Q0 P Y0)).
Qed.

End Tube.
