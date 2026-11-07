(** GluingS1indCom.v's premises at the base of a stuck composition in the circle, from the
    motive of the induction on [gs1] (GluingS1indIh.v's [s1ind_ih]) at the base at each stage:
    the base's [s1ind] glued at the motive's closure at the environment extended by the base
    ([gl_s1base_motive]), at each stage under GluingS1indExt.v's [genv_stuck_base], so glued at
    [TB] under [s1ind_comt]'s environment to the [s1ind] that [s1ind_comt] reads there
    ([gl_s1base]) by NbeS1indBaseVar.v's [s1base_teq] and [s1base_var]; and tied to it
    ([gtie_s1base]), by the tie of the [s1ind] of the variable under the extended substitution
    moved along the same relation. Its type is the composition's line at its source, by
    [E_com_refl], and the rule's branch at [loop], abstracted, is the path that
    GluingS1indCom.v's [Tp] asks ([s1ind_loop_path]). The rule's motive and branches under a
    substitution, at a later stage, are those under the substitution moved there
    ([s1ind_later_ty], [s1ind_later_tm] and [s1ind_later_loop]). Part (n4d7b3d2b2) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, after C3's GluingS1indHcomCase.v ([glued_s1ind_comt_base_ih],
    CartesianCircle), whose motive takes the branches as glued values; here the motive reads
    the rule, so the [s1ind] it glues is moved along the model.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export GluingS1indExt GluingS1indCom.
From Loquat.CartesianUniverses Require Import NbeS1indBaseVar NbeGlueCodes Presupposition NbeSbS1 SysLaws GluingTieUnglue.
Import ListNotations.

(** * The branch at [loop] as a path *)

(** The branch at [loop] of the rule [T_s1ind], abstracted, is a path from the branch at
    [base] to itself. *)
Lemma s1ind_loop_path phi Gamma C b l : wf_ty phi (TS1 :: Gamma) C ->
  has_ty (cshift_ctx phi) (dshift_ctx Gamma) l (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) ->
  tm_eq phi Gamma (tm_dsubst1 d0 l) b (ty_subst1 tbase C) -> tm_eq phi Gamma (tm_dsubst1 d1 l) b (ty_subst1 tbase C) ->
  has_ty phi Gamma (plam l) (TPath (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) b b).
Proof.
  intros HC Tl E0 E1; pose proof (has_ty_wf_ctx _ _ _ _ (proj1 (tm_eq_has_ty _ _ _ _ _ E0))) as HG.
  apply T_plam; [exact (has_ty_wf_ty _ _ _ _ Tl) | exact Tl | |]; rewrite ty_dsubst1_motive.
  - refine (E_conv _ _ _ _ _ _ E0 (ty_eq_subst1_both _ _ _ _ _ _ _ (TE_refl _ _ _ HC) _)).
    exact (E_sym _ _ _ _ _ (E_loop_end _ _ _ HG (Entailment.E_or_l _ _ _ (Entailment.E_refl _ _)))).
  - refine (E_conv _ _ _ _ _ _ E1 (ty_eq_subst1_both _ _ _ _ _ _ _ (TE_refl _ _ _ HC) _)).
    exact (E_sym _ _ _ _ _ (E_loop_end _ _ _ HG (Entailment.E_or_r _ _ _ (Entailment.E_refl _ _)))).
Qed.

(** * The rule's parts at a later stage *)

(** The motive and the branches of [s1ind] under a substitution, at a later stage, are
    those under the substitution moved to that stage, as GluingS1indExt.v moves it. *)
Lemma s1ind_later_ty sigma tau delta C : ty_dsubst sigma (ty_subst (up tau) (ty_dsubst delta C)) =
  ty_subst (up (fun n => tm_ren (fun k => k) (tm_dsubst sigma (tau n)))) (ty_dsubst (dcomp sigma delta) C).
Proof.
  rewrite (ty_dsubst_subst_up sigma tau delta _ C (seq_refl _)); apply ty_subst_ext; intros [| n]; [reflexivity |].
  unfold up, scons; cbn; rewrite tm_ren_id; reflexivity.
Qed.

Lemma s1ind_later_tm sigma tau delta b : tm_dsubst sigma (tm_subst tau (tm_dsubst delta b)) =
  tm_subst (fun n => tm_ren (fun k => k) (tm_dsubst sigma (tau n))) (tm_dsubst (dcomp sigma delta) b).
Proof. rewrite tm_dsubst_subst, tm_dsubst_comp; apply tm_subst_ext; intros n; rewrite tm_ren_id; reflexivity. Qed.

Lemma s1ind_later_loop sigma tau delta l : tm_dsubst (dup sigma) (tm_subst (dlift tau) (tm_dsubst (dup delta) l)) =
  tm_subst (dlift (fun n => tm_ren (fun k => k) (tm_dsubst sigma (tau n)))) (tm_dsubst (dup (dcomp sigma delta)) l).
Proof.
  rewrite tm_dsubst_subst, tm_dsubst_comp.
  rewrite (tm_dsubst_ext _ _ (dup (dcomp sigma delta)) (dcomp_dup_dup_seq sigma delta)).
  apply tm_subst_ext; intros n; unfold dlift, tm_dshift; rewrite tm_ren_id, !tm_dsubst_comp.
  apply tm_dsubst_ext; intros m; reflexivity.
Qed.

Section Base.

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
  (Hb : forall sigma, gs1 (dctx sigma Delta) (tm_dsubst sigma b) (comp_shift sigma (chbase X)))
  (IH : forall sigma, s1ind_ih phi Gamma C b0 l0 (dctx sigma Delta) (tm_dsubst sigma b) (comp_shift sigma (chbase X))).

Local Notation d := (dcomp dvar delta).
Local Notation wb := (comp_shift dvar (ceval b0 rho delta)).
Local Notation wl := (comp_shift dvar (ceval (plam l0) rho delta)).
Local Notation env := (cs1env X wb wl (cenv_shift dvar rho)).
Local Notation TB := (ty_subst (scons (var 0) (s1sub (var 0) d var)) (ty_ren (up_ren (fun k => 3 + k)) (ty_dsubst d C))).
Local Notation Bt := (s1ind (ty_ren (up_ren (fun k => 4 + k)) (ty_dsubst d C)) (var 2) (papp (var 3) (dvar 0)) (var 0)).
Local Notation E0 := (ccons (chbase X) rho).
Local Notation Bv := (s1ind (ty_ren (up_ren S) C) (tm_ren S b0) (tm_ren S l0) (var 0)).
Local Notation C0 := (ty_subst (up tau) (ty_dsubst delta C)).
Local Notation b0' := (tm_subst tau (tm_dsubst delta b0)).
Local Notation l0' := (tm_subst (dlift tau) (tm_dsubst (dup delta) l0)).
Local Notation A' := (ty_subst1 (fill TS1 r a t b) (ty_dshift C0)).
Local Notation bi := (s1ind C0 b0' l0' b).

Let G : cereg rho := proj1 (proj2 (proj2 (proj2 Hg))).
Let HD : wf_ctx [] Delta := proj1 (proj2 (proj2 Hg)).
Let Ru : creg (chbase X) := proj2 (creg_tube_base _ RX).
Let G0 : cereg E0 := cereg_ccons _ _ Ru G.

(** The glued substitution extended by the base at the stage [σ]. *)
Local Notation Es sigma := (ccons (comp_shift sigma (chbase X)) (cenv_ren (fun k => k) (cenv_shift sigma rho))).
Local Notation taus sigma := (fun n => tm_ren (fun k => k) (tm_dsubst sigma (tau n))).

Lemma ceenv_s1base sigma : ceenv (Es sigma) (cenv_shift sigma E0).
Proof. intros [| k]; [apply comp_eq_refl | apply comp_eq_ren_id]. Qed.

(** * Glued at the motive's closure *)

(** At each stage, the motive at the base glues the base's [s1ind] to the [s1ind] of the
    variable at the environment extended by the base. *)
Theorem gl_s1base_motive : exists k, gl k C E0 d Delta (ty_subst1 b C0) bi (ceval Bv E0 d).
Proof.
  destruct IC as (k & IC'); exists k; intros sigma.
  pose proof (genv_stuck_base phi Gamma Delta tau rho delta u X r r' a t b Hg RX Hc Y Ha Hu HK Hb sigma) as Hs.
  pose proof (proj1 (proj2 (proj2 (proj2 Hs)))) as GE.
  destruct (IC' _ _ _ _ Hs dvar) as (P & E & D & _).
  assert (D1 : glu k C (Es sigma) (dcomp sigma delta) P E)
    by exact (glu_ext _ _ _ _ _ _ _ _ (cereg_shift _ _ GE) GE (ceenv_shift_dvar _ GE) (dcomp_id_l _) D).
  assert (Sd : seq (dcomp sigma delta) (dcomp sigma d))
    by exact (dcomp_seq _ _ _ _ (seq_refl _) (seq_sym _ _ (dcomp_id_l _))).
  exists P, E; split; [exact (glu_ext _ _ _ _ _ _ _ _ GE (cereg_shift _ _ G0) (ceenv_s1base sigma) Sd D1) |].
  pose proof (IH sigma _ _ _ Hs k P E D1) as R.
  refine (glu_tm_comp _ _ _ _ _ _ _ _ _ _ _ D1 GE (creg_shift _ _ (creg_eval _ _ _ G0)) _ _).
  { apply comp_eq_sym; refine (comp_eq_trans _ _ _ (comp_eq_shift_eval _ _ _ _ G0) _).
    exact (comp_eq_eval _ _ _ _ _ (ceenv_sym _ _ (ceenv_s1base sigma)) (seq_sym _ _ Sd)). }
  rewrite ty_dsubst_subst1; cbn [tm_dsubst]; rewrite s1ind_later_ty, s1ind_later_tm, s1ind_later_loop; exact R.
Qed.

(** * At [s1ind_comt]'s environment *)

Let Tp : has_ty phi Gamma (plam l0) (TPath (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) b0 b0) :=
  s1ind_loop_path _ _ _ _ _ HC Tl Tl0 Tl1.
Let Hs : Instances.sat delta phi := proj1 Hg.
Let Hp : csub_per Gamma delta var rho var rho := proj1 (proj2 (proj2 (proj2 (proj2 Hg)))).
Let PS : s1parts X r a (chtube X) (chbase X) a := stuck_self Delta u X r r' a HD RX Hc Y.
Let E1 : cereg env :=
  cereg_cs1env _ _ _ _ RX (creg_shift _ _ (creg_eval _ _ _ G)) (creg_shift _ _ (creg_eval _ _ _ G)) (cereg_shift _ _ G).

(** The base's type, the composition's line at its source. *)
Lemma s1base_ty : ty_eq [] Delta (ty_subst1 b C0) (ty_dsubst1 r A').
Proof.
  pose proof (has_ty_wf_ctx _ _ _ _ Tb) as HG.
  pose proof (genv_wf_ty _ _ _ _ _ _ Hg _ (W_sigma _ _ _ _ (W_s1 _ _ HG) HC)) as HS.
  cbn [ty_dsubst ty_subst] in HS; destruct (wf_sigma_inv _ _ _ _ HS) as (_ & WC0).
  pose proof HK as (WA & Tt & Tb' & Etb).
  pose proof (E_com_refl _ _ _ _ _ _ _ _ (T_com _ _ _ r r a t b WA Tt Tb' Etb) (Entailment.E_refl _ _)) as Ec.
  rewrite ty_dsubst1_motive, fill_dsubst1.
  exact (ty_eq_subst1_both _ _ _ _ _ _ _ (TE_refl _ _ _ WC0) (E_sym _ _ _ _ _ Ec)).
Qed.

(** The base's [s1ind] glued at [TB] to the [s1ind] that [s1ind_comt] reads at the base. *)
Theorem gl_s1base : exists k, gl k TB env dvar Delta (ty_dsubst1 r A') bi (ceval Bt env dvar).
Proof.
  destruct gl_s1base_motive as (k1 & H1).
  destruct (s1base_teq phi Gamma delta rho C b0 l0 X r a Hs G Hp HC Tb Tp RX PS) as (k2 & K).
  pose proof (s1base_var phi Gamma delta rho C b0 l0 X r a Hs G Hp HC Tb Tp RX PS) as P.
  exists (max k1 k2).
  pose proof (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ G0 E1 K P H1) as H2.
  exact (gl_conv _ _ _ _ _ _ _ _ _ _ E1 H2 s1base_ty (Typing.E_refl _ _ _ _ (gl_typed _ _ _ _ _ _ _ _ H2))).
Qed.

(** The [s1ind] of the variable with the rule weakened, at the context extended by the
    scrutinee. *)
Lemma s1base_typed : has_ty phi (TS1 :: Gamma) Bv C.
Proof.
  pose proof (has_ty_wf_ctx _ _ _ _ Tb) as HG.
  pose proof (has_ty_wf_ctx _ _ _ _ Tl) as HG'.
  pose proof (wf_ctx_cons_s1 _ _ HG) as HG1.
  pose proof (wf_ctx_cons_s1 _ _ HG') as HG1'.
  replace C with (ty_subst1 (var 0) (ty_ren (up_ren S) C)) at 2
    by (unfold ty_subst1; rewrite ty_subst_ren, (ty_subst_ext _ _ var), ty_subst_id by (intros [| n]; reflexivity);
        reflexivity).
  apply T_s1ind.
  - exact (wf_ty_ren _ _ _ _ _ (ren_ok_up _ _ _ TS1 (ren_ok_shift _ TS1)) (wf_ctx_cons_s1 _ _ HG1) HC).
  - rewrite (ty_subst1_up_wk tbase C : ty_subst1 tbase (ty_ren (up_ren S) C) = _).
    exact (has_ty_ren _ _ _ _ _ _ (ren_ok_shift _ TS1) HG1 Tb).
  - unfold ty_dshift; rewrite ty_dsubst_ren,
      (ty_subst1_up_wk (tloop (dvar 0)) _ : ty_subst1 (tloop (dvar 0)) (ty_ren (up_ren S) _) = _).
    exact (has_ty_ren _ _ _ _ _ _ (ren_ok_shift _ TS1) HG1' Tl).
  - unfold tm_dsubst1; rewrite tm_dsubst_ren, (ty_subst1_up_wk tbase C : ty_subst1 tbase (ty_ren (up_ren S) C) = _).
    exact (tm_eq_ren _ _ _ _ _ _ _ (ren_ok_shift _ TS1) HG1 Tl0).
  - unfold tm_dsubst1; rewrite tm_dsubst_ren, (ty_subst1_up_wk tbase C : ty_subst1 tbase (ty_ren (up_ren S) C) = _).
    exact (tm_eq_ren _ _ _ _ _ _ _ (ren_ok_shift _ TS1) HG1 Tl1).
  - exact (T_var _ _ _ _ HG1 (in_here _ _)).
Qed.

(** The base's [s1ind] tied to the [s1ind] that [s1ind_comt] reads at the base. *)
Theorem gtie_s1base : gtie Delta (ty_dsubst1 r A') bi (ceval Bt env dvar).
Proof.
  pose proof (genv_stuck_base phi Gamma Delta tau rho delta u X r r' a t b Hg RX Hc Y Ha Hu HK Hb dvar) as Hs0.
  pose proof (genv_tm_tie _ _ _ _ _ _ _ _ s1base_typed Hs0) as Y0.
  pose proof (genv_ty_rel _ _ _ _ _ _ _ HC Hs0) as Q0.
  pose proof (proj1 (proj2 (proj2 (proj2 Hs0)))) as GE.
  (* The substitution, the type and the term at the identity stage. *)
  assert (Ets : forall n, scons (tm_dsubst dvar b) (taus dvar) n = scons b tau n)
    by (intros [| n]; cbn; rewrite ?tm_ren_id, tm_dsubst_id; reflexivity).
  rewrite (ty_subst_ext _ _ _ Ets), (ty_dsubst_ext _ _ _ (dcomp_id_l delta)) in Y0, Q0.
  rewrite (tm_subst_ext _ _ _ Ets), (tm_dsubst_ext _ _ _ (dcomp_id_l delta)) in Y0.
  rewrite dctx_id in Y0, Q0.
  assert (ET : ty_subst (scons b tau) (ty_dsubst delta C) = ty_subst1 b C0).
  { unfold ty_subst1; rewrite ty_subst_comp; apply ty_subst_ext; intros [| n]; [reflexivity |].
    cbn; rewrite tm_subst_ren, <- (tm_subst_id (tau n)) at 1; apply tm_subst_ext; intros m; reflexivity. }
  assert (Etm : tm_subst (scons b tau) (tm_dsubst delta Bv) = bi).
  { cbn [tm_dsubst tm_subst]; f_equal.
    - rewrite ty_dsubst_ren, ty_subst_ren; apply ty_subst_ext; intros [| n]; reflexivity.
    - rewrite tm_dsubst_ren, tm_subst_ren; reflexivity.
    - rewrite tm_dsubst_ren, tm_subst_ren; reflexivity. }
  rewrite ET in Y0, Q0; rewrite Etm in Y0.
  (* Moved to the environment extended by the base, and along the model. *)
  assert (Ee : ceenv (Es dvar) E0) by exact (ceenv_trans _ _ _ (ceenv_s1base dvar) (ceenv_shift_dvar _ G0)).
  apply (gtie_ext _ _ _ _ _ (creg_eval _ _ _ G0) (comp_eq_eval _ _ _ _ _ Ee (seq_refl _))) in Y0.
  apply (gty_rel_eenv _ _ _ _ _ _ _ GE G0 Ee (seq_refl _)) in Q0.
  destruct (s1base_teq phi Gamma delta rho C b0 l0 X r a Hs G Hp HC Tb Tp RX PS) as (k2 & K).
  pose proof (s1base_var phi Gamma delta rho C b0 l0 X r a Hs G Hp HC Tb Tp RX PS) as P.
  apply (proj2 (cper_teq _ _ _ _ _ _ _ _ _ G0 E1 K)) in P.
  exact (gtie_ty _ _ _ _ _ s1base_ty (gtie_along _ _ _ _ _ _ _ _ G0 Q0 P Y0)).
Qed.

End Base.
