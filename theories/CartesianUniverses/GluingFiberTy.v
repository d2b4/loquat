(** A fiber's instance read by C4's gluing family (Gluing.v): given the function and the point glued
    and tied to closures [F] and [V], the type [hfiber T B f v] holds at the family's reading of
    [hfiber Tc Bc F V] ([gfiber_of]). Part (n4e5c1) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingContrAt.v (CartesianCircle), whose [glued_ty_hfiber]
    has the same parts. Departure: the reading is by [gsigma_of] and [gpath_const], through the
    relation of GluingFiberRel.v, since an instance's former is not read from its type.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export GluingPathConst GluingFiberRel.
From Loquat.CartesianUniverses Require Import GluingKanStage NbeNeApp NbeSimClo Presupposition NbeSemComplete.
Import ListNotations.

(** * The value of a function at the family's variable *)

Lemma gtie_app_cons Delta Y t F a E D : cereg E -> creg a ->
  gtie Delta Y t (capp (ceval F E D) a) -> gtie Delta Y t (ceval (app (tm_ren S F) (var 0)) (ccons a E) D).
Proof.
  intros G Ra H.
  assert (GA : cereg (ccons a E)) by (apply cereg_ccons; [exact Ra | exact G]).
  assert (RF : creg (ceval (tm_ren S F) (ccons a E) D)) by (apply creg_eval, GA).
  refine (gtie_ccof _ _ _ _ _ (creg_eval _ _ _ GA) (ccof_sym _ _ (ccof_eval_app _ _ _ _ GA)) _).
  refine (gtie_ccof _ _ _ (capp (ceval (tm_ren S F) (ccons a E) D) a) _ (creg_app _ _ RF (creg_eval _ _ _ GA)) _ _).
  { apply ccof_app; [exact RF | exact RF | exact Ra | apply creg_eval, GA | apply ccof_refl |
      apply ccof_sym, (ccof_var 0 _ _ GA)]. }
  exact (gtie_csim _ _ _ _ _ (creg_app _ _ RF Ra) (csim_capp _ _ _ _ (csim_ren_cons F a E D) (csim_refl _)) H).
Qed.

Lemma cper_r_app_cons X E0 D0 c F a E D : cereg E0 -> cereg E -> creg a ->
  cper X E0 D0 c (capp (ceval F E D) a) -> cper X E0 D0 c (ceval (app (tm_ren S F) (var 0)) (ccons a E) D).
Proof.
  intros G0 G Ra H.
  assert (GA : cereg (ccons a E)) by (apply cereg_ccons; [exact Ra | exact G]).
  assert (RF : creg (ceval (tm_ren S F) (ccons a E) D)) by (apply creg_eval, GA).
  refine (cper_r_ccof _ _ _ _ _ _ G0 (creg_eval _ _ _ GA) (ccof_sym _ _ (ccof_eval_app _ _ _ _ GA)) _).
  refine (cper_r_ccof _ _ _ _ (capp (ceval (tm_ren S F) (ccons a E) D) a) _ G0 (creg_app _ _ RF (creg_eval _ _ _ GA)) _ _).
  { apply ccof_app; [exact RF | exact RF | exact Ra | apply creg_eval, GA | apply ccof_refl |
      apply ccof_sym, (ccof_var 0 _ _ GA)]. }
  exact (cper_r_sim _ _ _ _ (capp (ceval F E D) a) _ G0 (creg_app _ _ RF Ra)
    (csim_capp _ _ _ _ (csim_ren_cons F a E D) (csim_refl _)) H).
Qed.

(** * A function type's relation at its domain *)

Lemma gty_rel_fun_dom Gamma T B Tc Bc E D : cereg E ->
  gty_rel Gamma (TPi T (ty_ren S B)) (TPi Tc (ty_ren S Bc)) E D -> gty_rel Gamma T Tc E D.
Proof.
  intros Gr Rf tau xi Delta Hxi HD; destruct (Rf tau xi Delta Hxi HD) as (k & C); exists k.
  rewrite ty_fun_later in C.
  pose proof (cereg_cenv_ctx Delta (fun k => k)) as GE.
  pose proof (cereg_ren xi _ (cereg_shift tau _ Gr)) as Gx.
  pose proof (proj1 (cteq_fun_at _ _ _ _ _ _ _ _ _ GE Gx C (fun n => n) dvar)) as C1.
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ (cereg_ren _ _ (cereg_shift _ _ GE)) (cereg_ren _ _ (cereg_shift _ _ Gx)) GE Gx
    (ceenv_ren_id_shift _ GE) (dcomp_id_l _) (ceenv_ren_id_shift _ Gx) (dcomp_id_l _) C1).
Qed.

(** * The fiber's family *)

Lemma gfiber_path l Tc Bc F V E D Delta T1 B1 f1 v1 b x P Q : cereg E -> wf_ctx [] Delta ->
  (forall s, cteq l Bc (cenv_shift s E) (dcomp s D) Bc (cenv_shift s E) (dcomp s D)) ->
  gty l Bc E D Delta B1 ->
  wf_ty [] (T1 :: Delta) (ty_ren S B1) -> has_ty [] Delta b T1 ->
  gl l (TPi Tc (ty_ren S Bc)) E D Delta (TPi T1 (ty_ren S B1)) f1 (ceval F E D) ->
  gtie Delta (TPi T1 (ty_ren S B1)) f1 (ceval F E D) ->
  cper (TPi Tc (ty_ren S Bc)) E D (ceval F E D) (ceval F E D) ->
  gl l Bc E D Delta B1 v1 (ceval V E D) -> gtie Delta B1 v1 (ceval V E D) -> cper Bc E D (ceval V E D) (ceval V E D) ->
  cper Tc E D x x -> gl l Tc E D Delta T1 b x -> gtie Delta T1 b x ->
  wf_ty [] Delta (TPath (ty_dshift B1) (app f1 b) v1) ->
  gty_rel Delta (TPath (ty_dshift B1) (app f1 b) v1)
    (TPath (ty_dshift (ty_ren S Bc)) (app (tm_ren S F) (var 0)) (tm_ren S V)) (ccons x E) D ->
  glu l (TPath (ty_dshift (ty_ren S Bc)) (app (tm_ren S F) (var 0)) (tm_ren S V)) (ccons x E) D P Q ->
  P Delta (TPath (ty_dshift B1) (app f1 b) v1).
Proof.
  intros Gr Wd HB GB WB Tb Gf Yf PF Gv Yv PV Px Gb Yb WF Rel Dg.
  pose proof (proj1 (cper_reg _ _ _ _ _ Px)) as Rx.
  pose proof (cereg_ccons _ _ Rx Gr) as Gc.
  pose proof (creg_eval F _ D Gr) as RF.
  assert (HC : forall s, cteq l Bc (cenv_shift s E) (dcomp s D) (ty_ren S Bc) (cenv_shift s (ccons x E)) (dcomp s D)).
  { intros s; pose proof (cereg_shift s _ Gr) as Gs; pose proof (cereg_shift s _ Gc) as Gs2.
    apply (proj2 (cteq_ty_ren_r _ _ _ _ _ _ _ _ Gs Gs2)); exact (HB s). }
  assert (HM : forall c, cper Bc E D c c -> cper (ty_ren S Bc) (ccons x E) D c c).
  { intros c H0; apply (proj2 (cper_ty_ren _ _ _ _ _ _ Gc)); exact H0. }
  assert (Pa := cper_fun_app _ _ _ _ _ _ _ _ Gr PF Px).
  assert (Ya := gtie_app _ _ _ _ _ _ _ _ WB Tb (TE_refl _ _ _ (has_ty_wf_ty _ _ _ _ (gl_typed _ _ _ _ _ _ _ _ Gf))) RF Rx Yf Yb).
  rewrite ty_subst1_shift in Ya.
  pose proof (gl_app_const _ _ _ _ _ _ _ _ _ _ _ _ _ Gr RF Wd HB PF Px Gf Gb Yb GB) as G0.
  refine (gpath_const _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gc Gr HC GB G0 (gtie_app_cons _ _ _ _ _ _ _ Gr Rx Ya) _ Gv _ _ _ _ WF Rel Dg).
  - apply cper_r_app_cons; [exact Gc | exact Gr | exact Rx |]; apply HM, Pa.
  - exact (gtie_csim _ _ _ _ _ (creg_eval _ _ _ Gc) (csim_ren_cons _ _ _ _) Yv).
  - exact (cper_r_sim _ _ _ _ (ceval V E D) _ Gc (creg_eval _ _ _ Gc) (csim_ren_cons _ _ _ _) (HM _ PV)).
Qed.

(** * The fiber *)

Section Fiber.
Variables (l : nat) (T B : ty) (f v : tm) (Tc Bc : ty) (F V : tm) (E0 : cenv) (D0 : stage) (Gamma : list ty).
Local Notation Ex xi s := (cenv_ren xi (cenv_shift s E0)).
Hypotheses (Gr : cereg E0) (WF : wf_ty [] Gamma (hfiber T B f v))
  (GT : gty l Tc E0 D0 Gamma T) (GB : gty l Bc E0 D0 Gamma B)
  (HB0 : forall xi s, cteq l Bc (Ex xi s) (dcomp s D0) Bc (Ex xi s) (dcomp s D0))
  (Rf : gty_rel Gamma (TPi T (ty_ren S B)) (TPi Tc (ty_ren S Bc)) E0 D0)
  (Gf : gl l (TPi Tc (ty_ren S Bc)) E0 D0 Gamma (TPi T (ty_ren S B)) f (ceval F E0 D0))
  (Yf : gtie Gamma (TPi T (ty_ren S B)) f (ceval F E0 D0))
  (PF : forall xi s, cper (TPi Tc (ty_ren S Bc)) (Ex xi s) (dcomp s D0) (ceval F (Ex xi s) (dcomp s D0)) (ceval F (Ex xi s) (dcomp s D0)))
  (Gv : gl l Bc E0 D0 Gamma B v (ceval V E0 D0)) (Yv : gtie Gamma B v (ceval V E0 D0))
  (PV : forall xi s, cper Bc (Ex xi s) (dcomp s D0) (ceval V (Ex xi s) (dcomp s D0)) (ceval V (Ex xi s) (dcomp s D0))).

Theorem gfiber_rel : gty_rel Gamma (hfiber T B f v) (hfiber Tc Bc F V) E0 D0.
Proof. exact (proj1 (gty_rel_fiber _ _ _ _ _ _ _ _ _ _ _ Gr Rf Yf Yv)). Qed.

Theorem gfiber_of P Q : glu l (hfiber Tc Bc F V) E0 D0 P Q -> P Gamma (hfiber T B f v).
Proof.
  intros D; pose proof gfiber_rel as Rel; unfold hfiber in *.
  pose proof D as D1; destruct (glu_sigma_inv _ _ _ _ _ _ _ _ D1) as (PA & EA & PB & EB & DA & DB & _ & _).
  destruct (wf_sigma_inv _ _ _ _ WF) as (WT & WP).
  pose proof (wf_ty_wf_ctx _ _ _ WP) as Wc.
  refine (gsigma_of _ _ _ _ _ _ _ _ _ _ Gr WF Wc Rel _ _ _ D).
  - exact (gty_rel_fun_dom _ _ _ _ _ _ _ Gr Rf).
  - intros sigma xi Delta Hxi HD; exact (gty_at _ _ _ _ _ _ (cereg_ren _ _ (cereg_shift _ _ Gr)) (gty_later _ _ _ _ _ _ _ _ _ Gr Hxi HD GT)).
  - intros sigma xi Delta Hxi HD b x Hx Gb Yb.
    set (T1 := ty_ren xi (ty_dsubst sigma T)) in *; set (B1 := ty_ren xi (ty_dsubst sigma B)).
    set (f1 := tm_ren xi (tm_dsubst sigma f)); set (v1 := tm_ren xi (tm_dsubst sigma v)).
    pose proof (cereg_ren xi _ (cereg_shift sigma _ Gr)) as Gx.
    assert (EH : ty_ren (up_ren xi) (ty_dsubst sigma (TPath (ty_dshift (ty_ren S B)) (app (tm_ren S f) (var 0)) (tm_ren S v)))
      = TPath (ty_dshift (ty_ren S B1)) (app (tm_ren S f1) (var 0)) (tm_ren S v1)).
    { pose proof (ty_ren_hfiber xi (ty_dsubst sigma T) (ty_dsubst sigma B) (tm_dsubst sigma f) (tm_dsubst sigma v)) as E1.
      pose proof (ty_dsubst_hfiber sigma T B f v) as E2; unfold hfiber in E1, E2.
      rewrite <- E2 in E1; exact (f_equal (fun X => match X with TSigma _ Y => Y | _ => X end) E1). }
    rewrite EH, hfiber_path_ty.
    assert (Rel1 : gty_rel Delta (TSigma T1 (TPath (ty_dshift (ty_ren S B1)) (app (tm_ren S f1) (var 0)) (tm_ren S v1)))
      (TSigma Tc (TPath (ty_dshift (ty_ren S Bc)) (app (tm_ren S F) (var 0)) (tm_ren S V))) (Ex xi sigma) (dcomp sigma D0)).
    { rewrite <- EH; exact (gty_rel_later _ _ _ _ _ _ _ _ Gr Hxi Rel). }
    pose proof (proj1 (cper_reg _ _ _ _ _ Hx)) as Rx.
    pose proof (gty_rel_family TSigma _ _ (fun k X Y E1 D1 E2 D2 G1 G2 C => proj2 (cteq_sigma_parts _ _ _ _ _ _ _ _ _ G1 G2 C))
      (fun _ _ _ => eq_refl) (fun _ _ _ => eq_refl) _ _ _ _ _ _ _ Gx Rx Rel1 Yb) as Rel2.
    rewrite hfiber_path_ty in Rel2.
    assert (WFl : wf_ty [] Delta (TSigma T1 (TPath (ty_dshift (ty_ren S B1)) (app (tm_ren S f1) (var 0)) (tm_ren S v1)))).
    { pose proof (proj1 (proj2 judg_ren) _ _ _ (proj1 (proj2 judg_dsubst) _ _ _ WF sigma) _ _ Hxi HD) as W.
      cbn [ty_dsubst ty_ren] in W |- *; cbn [ty_dsubst ty_ren] in EH; rewrite EH in W; exact W. }
    destruct (wf_sigma_inv _ _ _ _ WFl) as (WT1 & WP1).
    pose proof (wf_ty_subst1 _ _ _ _ _ HD WP1 (gl_typed _ _ _ _ _ _ _ _ Gb)) as WP2; rewrite hfiber_path_ty in WP2.
    pose proof (gl_later _ _ _ _ _ _ _ _ sigma xi Delta Gr Hxi HD Gf) as Gf1; rewrite ty_fun_later in Gf1.
    pose proof (gtie_later_eval _ _ _ _ _ _ sigma xi Delta Gr Hxi Yf) as Yf1; rewrite ty_fun_later in Yf1.
    exists (PB xi sigma x), (EB xi sigma x); split; [exact (DB xi sigma x Hx) |].
    refine (gfiber_path _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gx HD _ (gty_later _ _ _ _ _ _ _ _ _ Gr Hxi HD GB) _ (gl_typed _ _ _ _ _ _ _ _ Gb)
      Gf1 Yf1 (PF xi sigma) (gl_later _ _ _ _ _ _ _ _ sigma xi Delta Gr Hxi HD Gv) (gtie_later_eval _ _ _ _ _ _ sigma xi Delta Gr Hxi Yv)
      (PV xi sigma) Hx Gb Yb WP2 Rel2 (DB xi sigma x Hx)).
    + intros s.
      pose proof (HB0 xi (dcomp s sigma)) as C.
      pose proof (cereg_ren xi _ (cereg_shift (dcomp s sigma) _ Gr)) as G1.
      pose proof (cereg_shift s _ Gx) as G2.
      exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G1 G1 G2 G2 (ceenv_ren_shift _ _ _ _ Gr) (dcomp_assoc _ _ _) (ceenv_ren_shift _ _ _ _ Gr) (dcomp_assoc _ _ _) C).
    + exact (proj2 (wf_pi_inv _ _ _ _ (has_ty_wf_ty _ _ _ _ (gl_typed _ _ _ _ _ _ _ _ Gf1)))).
Qed.
End Fiber.

(** * Examples *)

(** The fiber of a function between the booleans. *)
Example gfiber_of_bool l T B f v F V E0 D0 Gamma P Q : cereg E0 -> wf_ty [] Gamma (hfiber T B f v) ->
  gty l TBool E0 D0 Gamma T -> gty l TBool E0 D0 Gamma B ->
  (forall xi s, cteq l TBool (cenv_ren xi (cenv_shift s E0)) (dcomp s D0) TBool (cenv_ren xi (cenv_shift s E0)) (dcomp s D0)) ->
  gty_rel Gamma (TPi T (ty_ren S B)) (TPi TBool (ty_ren S TBool)) E0 D0 ->
  gl l (TPi TBool (ty_ren S TBool)) E0 D0 Gamma (TPi T (ty_ren S B)) f (ceval F E0 D0) ->
  gtie Gamma (TPi T (ty_ren S B)) f (ceval F E0 D0) ->
  (forall xi s, cper (TPi TBool (ty_ren S TBool)) (cenv_ren xi (cenv_shift s E0)) (dcomp s D0)
     (ceval F (cenv_ren xi (cenv_shift s E0)) (dcomp s D0)) (ceval F (cenv_ren xi (cenv_shift s E0)) (dcomp s D0))) ->
  gl l TBool E0 D0 Gamma B v (ceval V E0 D0) -> gtie Gamma B v (ceval V E0 D0) ->
  (forall xi s, cper TBool (cenv_ren xi (cenv_shift s E0)) (dcomp s D0)
     (ceval V (cenv_ren xi (cenv_shift s E0)) (dcomp s D0)) (ceval V (cenv_ren xi (cenv_shift s E0)) (dcomp s D0))) ->
  glu l (hfiber TBool TBool F V) E0 D0 P Q -> P Gamma (hfiber T B f v).
Proof. intros; eapply gfiber_of; eassumption. Qed.
