(** A contractibility's instance read by C4's gluing family (Gluing.v): given a type glued and related
    to a closure [Xc], and the relation of its contractibility, the type [contractible X] holds at
    the family's reading of [contractible Xc] ([gcontr_of]). Part (n4e5c1) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingContrAt.v (CartesianCircle). Departure: as in
    GluingFiberTy.v, the reading goes through the relation to the closure.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export GluingFiberTy.
From Loquat.CartesianUniverses Require Import GluingPiParts GluingTeq NbeKanPiLaws NbeNeApp NbeSemComplete Presupposition.
Import ListNotations.

(** * The contractible's paths *)

Lemma path_inst g B a : ty_subst1 g (TPath (ty_dshift (ty_ren S B)) (tm_ren S a) (var 0)) = TPath (ty_dshift B) a g.
Proof.
  unfold ty_subst1; cbn.
  rewrite ty_subst_dshift, ty_subst_ren, tm_subst_ren, ty_subst_id, tm_subst_id.
  reflexivity.
Qed.

Lemma path_unwk b X :
  ty_subst (up (scons b var)) (TPath (ty_dshift (ty_ren S (ty_ren S X))) (var 1) (var 0)) =
  TPath (ty_dshift (ty_ren S X)) (tm_ren S b) (var 0).
Proof.
  cbn [ty_subst tm_subst up scons]; rewrite ty_subst_dshift, ty_subst_up_shift.
  change (ty_subst (scons b var) (ty_ren S X)) with (ty_subst1 b (ty_ren S X)); rewrite ty_subst1_shift; reflexivity.
Qed.

Lemma path_later xi sigma X b :
  ty_ren (up_ren xi) (ty_dsubst sigma (TPath (ty_dshift (ty_ren S X)) (tm_ren S b) (var 0))) =
  TPath (ty_dshift (ty_ren S (ty_ren xi (ty_dsubst sigma X)))) (tm_ren S (tm_ren xi (tm_dsubst sigma b))) (var 0).
Proof.
  cbn [ty_dsubst ty_ren tm_dsubst tm_ren].
  now rewrite ty_dsubst_up_shift, ty_dsubst_ren, tm_dsubst_ren, ty_ren_dshift, ty_ren_up_shift, tm_ren_up_shift.
Qed.

Lemma gtie_cper Delta Y u c c' A E D : cereg E -> wf_ctx [] Delta -> creg c -> creg c' -> gty_rel Delta Y A E D ->
  gtie Delta Y u c -> gtie Delta Y u c' -> cper A E D c c'.
Proof.
  intros Gr Wd Rc Rc' Rel Hy Hy'.
  destruct (gty_rel_id _ _ _ _ _ Gr Wd Rel) as (k & C).
  pose proof (cereg_cenv_ctx Delta (fun k => k)) as GE.
  pose proof (gtie_id _ _ _ _ Wd Rc Hy) as P.
  pose proof (gtie_id _ _ _ _ Wd Rc' Hy') as P'.
  exact (proj1 (cper_teq _ _ _ _ _ _ _ _ _ GE Gr C) (cper_trans _ _ _ _ _ _ GE (cper_sym _ _ _ _ _ GE P) P')).
Qed.

Lemma gtie_self Delta Y u c A E D : cereg E -> wf_ctx [] Delta -> creg c -> gty_rel Delta Y A E D ->
  gtie Delta Y u c -> cper A E D c c.
Proof. intros Gr Wd Rc Rel Hy; exact (gtie_cper _ _ _ _ _ _ _ _ Gr Wd Rc Rc Rel Hy Hy). Qed.

Lemma gcontr_path l Xc E D Delta X2 b1 b2 c1 c2 E2 P Q : cereg E -> cereg E2 -> creg c1 -> creg c2 -> wf_ctx [] Delta ->
  ceenv (fun k => E2 (S (S k))) E -> comp_eq (E2 1) c1 -> comp_eq (E2 0) c2 ->
  (forall s, cteq l Xc (cenv_shift s E) (dcomp s D) Xc (cenv_shift s E) (dcomp s D)) ->
  gty l Xc E D Delta X2 -> gty_rel Delta X2 Xc E D ->
  gl l Xc E D Delta X2 b1 c1 -> gtie Delta X2 b1 c1 -> gl l Xc E D Delta X2 b2 c2 -> gtie Delta X2 b2 c2 ->
  wf_ty [] Delta (TPath (ty_dshift X2) b1 b2) ->
  gty_rel Delta (TPath (ty_dshift X2) b1 b2) (TPath (ty_dshift (ty_ren S (ty_ren S Xc))) (var 1) (var 0)) E2 D ->
  glu l (TPath (ty_dshift (ty_ren S (ty_ren S Xc))) (var 1) (var 0)) E2 D P Q -> P Delta (TPath (ty_dshift X2) b1 b2).
Proof.
  intros Gr G2 R1 R2 Wd Et E1 E0 HX GX RX Gb1 Y1 Gb2 Y2 WF Rel Dg.
  assert (HC : forall s, cteq l Xc (cenv_shift s E) (dcomp s D) (ty_ren S (ty_ren S Xc)) (cenv_shift s E2) (dcomp s D)).
  { intros s; pose proof (cereg_shift s _ Gr) as GE; pose proof (cereg_shift s _ G2) as G3.
    apply (proj2 (cteq_ty_ren_r _ _ _ _ _ _ _ _ GE G3)).
    apply (proj2 (cteq_ty_ren_r _ _ _ _ _ _ _ _ GE (fun k => G3 (S k)))).
    exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ GE GE GE (fun k => G3 _) (ceenv_refl _) (seq_refl _)
      (ceenv_shift _ _ _ (ceenv_sym _ _ Et)) (seq_refl _) (HX s)). }
  assert (Hty : forall c k, creg c -> cper Xc E D c c -> ccof c (ceval (var k) E2 D) ->
    cper (ty_ren S (ty_ren S Xc)) E2 D c (ceval (var k) E2 D)).
  { intros c k Rc Pc Cc.
    apply (proj2 (cper_ty_ren _ _ _ _ _ _ G2)), (proj2 (cper_ty_ren _ _ _ _ _ _ (fun n => G2 (S n)))).
    refine (cper_r_ccof _ _ _ _ _ _ (fun n => G2 _) (creg_eval _ _ _ G2) Cc _).
    exact (cper_eenv _ _ _ _ _ _ _ Gr (fun n => G2 _) (ceenv_sym _ _ Et) (seq_refl _) Pc). }
  assert (C1 : ccof c1 (ceval (var 1) E2 D))
    by exact (ccof_trans _ _ _ (ccof_comp_eq _ _ (comp_eq_sym _ _ E1)) (ccof_sym _ _ (ccof_var 1 _ _ G2))).
  assert (C0 : ccof c2 (ceval (var 0) E2 D))
    by exact (ccof_trans _ _ _ (ccof_comp_eq _ _ (comp_eq_sym _ _ E0)) (ccof_sym _ _ (ccof_var 0 _ _ G2))).
  refine (gpath_const _ _ _ _ _ _ _ _ _ _ _ _ _ _ G2 Gr HC GX Gb1 _ _ Gb2 _ _ _ _ WF Rel Dg).
  - exact (gtie_ccof _ _ _ _ _ (creg_eval _ _ _ G2) C1 Y1).
  - exact (Hty _ _ R1 (gtie_self _ _ _ _ _ _ _ Gr Wd R1 RX Y1) C1).
  - exact (gtie_ccof _ _ _ _ _ (creg_eval _ _ _ G2) C0 Y2).
  - exact (Hty _ _ R2 (gtie_self _ _ _ _ _ _ _ Gr Wd R2 RX Y2) C0).
Qed.

(** * The contractible *)

Section Contr.
Variables (l : nat) (X Xc : ty) (E0 : cenv) (D0 : stage) (Gamma : list ty).
Local Notation Ex xi s := (cenv_ren xi (cenv_shift s E0)).
Hypotheses (Gr : cereg E0) (WF : wf_ty [] Gamma (contractible X))
  (GX : gty l Xc E0 D0 Gamma X) (RX : gty_rel Gamma X Xc E0 D0)
  (Rc : gty_rel Gamma (contractible X) (contractible Xc) E0 D0)
  (HX0 : forall xi s, cteq l Xc (Ex xi s) (dcomp s D0) Xc (Ex xi s) (dcomp s D0)).

Let HX1 xi sigma xi2 s2 : cteq l Xc (cenv_ren xi2 (cenv_shift s2 (Ex xi sigma))) (dcomp s2 (dcomp sigma D0))
  Xc (cenv_ren xi2 (cenv_shift s2 (Ex xi sigma))) (dcomp s2 (dcomp sigma D0)).
Proof.
  pose proof (HX0 (fun n => xi2 (xi n)) (dcomp s2 sigma)) as C.
  pose proof (cereg_ren (fun n => xi2 (xi n)) _ (cereg_shift (dcomp s2 sigma) _ Gr)) as G1.
  pose proof (cereg_ren xi2 _ (cereg_shift s2 _ (cereg_ren xi _ (cereg_shift sigma _ Gr)))) as G2.
  exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G1 G1 G2 G2 (ceenv_ren_later _ _ _ _ _ Gr) (dcomp_assoc _ _ _) (ceenv_ren_later _ _ _ _ _ Gr) (dcomp_assoc _ _ _) C).
Qed.

Theorem gcontr_of P Q : glu l (contractible Xc) E0 D0 P Q -> P Gamma (contractible X).
Proof.
  intros D; pose proof Rc as Rel; pose proof WF as WF0; unfold contractible in *.
  destruct (glu_sigma_inv _ _ _ _ _ _ _ _ D) as (PA & EA & PB & EB & DA & DB & _ & _).
  destruct (wf_sigma_inv _ _ _ _ WF0) as (WT & WP).
  refine (gsigma_of _ _ _ _ _ _ _ _ _ _ Gr WF0 (wf_ty_wf_ctx _ _ _ WP) Rel RX _ _ D).
  - intros sigma xi Delta Hxi HD; exact (gty_at _ _ _ _ _ _ (cereg_ren _ _ (cereg_shift _ _ Gr)) (gty_later _ _ _ _ _ _ _ _ _ Gr Hxi HD GX)).
  - intros sigma xi Delta Hxi HD b x Hx Gb Yb.
    set (X1 := ty_ren xi (ty_dsubst sigma X)) in *.
    pose proof (cereg_ren xi _ (cereg_shift sigma _ Gr)) as Gx.
    pose proof (proj1 (cper_reg _ _ _ _ _ Hx)) as Rx.
    pose proof (cereg_ccons _ _ Rx Gx) as Gcx.
    assert (EH : ty_ren (up_ren xi) (ty_dsubst sigma
        (TPi (ty_ren S X) (TPath (ty_dshift (ty_ren S (ty_ren S X))) (var 1) (var 0)))) =
      TPi (ty_ren S X1) (TPath (ty_dshift (ty_ren S (ty_ren S X1))) (var 1) (var 0))).
    { pose proof (ty_ren_contractible xi (ty_dsubst sigma X)) as E1.
      pose proof (ty_dsubst_contractible sigma X) as E2; unfold contractible in E1, E2.
      rewrite <- E2 in E1; exact (f_equal (fun Y => match Y with TSigma _ Z => Z | _ => Y end) E1). }
    assert (Rel1 : gty_rel Delta (TSigma X1 (TPi (ty_ren S X1) (TPath (ty_dshift (ty_ren S (ty_ren S X1))) (var 1) (var 0))))
      (TSigma Xc (TPi (ty_ren S Xc) (TPath (ty_dshift (ty_ren S (ty_ren S Xc))) (var 1) (var 0)))) (Ex xi sigma) (dcomp sigma D0)).
    { rewrite <- EH; exact (gty_rel_later _ _ _ _ _ _ _ _ Gr Hxi Rel). }
    pose proof (gty_rel_family TSigma _ _ (fun k Y Z E1 D1 E2 D2 G1 G2 C => proj2 (cteq_sigma_parts _ _ _ _ _ _ _ _ _ G1 G2 C))
      (fun _ _ _ => eq_refl) (fun _ _ _ => eq_refl) _ _ _ _ _ _ _ Gx Rx Rel1 Yb) as Rel2.
    assert (WF1 : wf_ty [] Delta (TSigma X1 (TPi (ty_ren S X1) (TPath (ty_dshift (ty_ren S (ty_ren S X1))) (var 1) (var 0))))).
    { pose proof (proj1 (proj2 judg_ren) _ _ _ (proj1 (proj2 judg_dsubst) _ _ _ WF0 sigma) _ _ Hxi HD) as W.
      cbn [ty_dsubst ty_ren] in W |- *; cbn [ty_dsubst ty_ren] in EH; rewrite EH in W; exact W. }
    destruct (wf_sigma_inv _ _ _ _ WF1) as (_ & WP1).
    pose proof (wf_ty_subst1 _ _ _ _ _ HD WP1 (gl_typed _ _ _ _ _ _ _ _ Gb)) as WP2.
    rewrite ty_subst1_pi_shift, path_unwk in WP2, Rel2.
    rewrite EH, ty_subst1_pi_shift, path_unwk.
    destruct (wf_pi_inv _ _ _ _ WP2) as (WX1 & WR).
    destruct (glu_pi_inv _ _ _ _ _ _ _ _ (DB xi sigma x Hx)) as (PA2 & EA2 & PB2 & EB2 & DA2 & DB2 & _ & _).
    pose proof (gty_rel_later _ _ _ _ _ _ _ _ Gr Hxi RX) as RX1; fold X1 in RX1.
    exists (PB xi sigma x), (EB xi sigma x); split; [exact (DB xi sigma x Hx) |].
    refine (gpi_of _ _ _ _ _ _ _ _ _ _ Gcx WP2 (wf_ty_wf_ctx _ _ _ WR) Rel2 _ _ _ (DB xi sigma x Hx)).
    + intros tau xi' Delta' Hx' HD'; destruct (RX1 tau xi' Delta' Hx' HD') as (k & C); exists k.
      apply (proj2 (cteq_ty_ren_r _ _ _ _ _ _ _ _ (cereg_cenv_ctx Delta' (fun k => k)) (cereg_ren _ _ (cereg_shift _ _ Gcx)))); exact C.
    + intros s2 x2 D2 Hx2 HD2.
      pose proof (cereg_ren x2 _ (cereg_shift s2 _ Gx)) as G2.
      pose proof (gty_at _ _ _ _ _ _ G2 (gty_later _ _ _ _ _ _ _ _ _ Gx Hx2 HD2 (gty_later _ _ _ _ _ _ _ _ _ Gr Hxi HD GX))) as H1.
      refine (gty_one_model _ _ _ _ _ _ _ _ _ G2 (cereg_ren _ _ (cereg_shift _ _ Gcx)) _ H1).
      apply (proj2 (cteq_ty_ren_r _ _ _ _ _ _ _ _ G2 (cereg_ren _ _ (cereg_shift _ _ Gcx)))); exact (HX1 xi sigma x2 s2).
    + intros s2 x2 D2 Hx2 HD2 b2 y Hy Gb2 Yb2.
      rewrite path_later, path_inst.
      set (X2 := ty_ren x2 (ty_dsubst s2 X1)) in *.
      set (b' := tm_ren x2 (tm_dsubst s2 b)).
      pose proof (cereg_ren x2 _ (cereg_shift s2 _ Gx)) as G2.
      pose proof (cereg_ren x2 _ (cereg_shift s2 _ Gcx)) as G2c.
      pose proof (proj1 (cper_reg _ _ _ _ _ Hy)) as Ry.
      pose proof (gty_rel_later _ _ _ _ _ _ _ _ Gcx Hx2 Rel2) as Rel3.
      assert (EK : ty_ren x2 (ty_dsubst s2 (TPi X1 (TPath (ty_dshift (ty_ren S X1)) (tm_ren S b) (var 0)))) =
        TPi X2 (TPath (ty_dshift (ty_ren S X2)) (tm_ren S b') (var 0))).
      { cbn [ty_dsubst ty_ren]; pose proof (path_later x2 s2 X1 b) as E1; cbn [ty_dsubst ty_ren tm_dsubst tm_ren] in E1 |- *; rewrite E1; reflexivity. }
      rewrite EK in Rel3.
      pose proof (gty_rel_family TPi _ _ (fun k Y Z E1 D1 E2 D3 G3 G4 C => cteq_pi_parts _ _ _ _ _ _ _ _ _ G3 G4 C)
        (fun _ _ _ => eq_refl) (fun _ _ _ => eq_refl) _ _ _ _ _ _ _ G2c Ry Rel3 Yb2) as Rel4.
      rewrite path_inst in Rel4.
      assert (WX : wf_ty [] D2 (TPath (ty_dshift X2) b' b2)).
      { pose proof (proj1 (proj2 judg_ren) _ _ _ (proj1 (proj2 judg_dsubst) _ _ _ WP2 s2) _ _ Hx2 HD2) as W.
        rewrite EK in W; destruct (wf_pi_inv _ _ _ _ W) as (_ & W2).
        pose proof (wf_ty_subst1 _ _ _ _ _ HD2 W2 (gl_typed _ _ _ _ _ _ _ _ Gb2)) as W3.
        rewrite path_inst in W3; exact W3. }
      exists (PB2 x2 s2 y), (EB2 x2 s2 y); split; [exact (DB2 x2 s2 y Hy) |].
      assert (HC : forall s, cteq l Xc (cenv_shift s (cenv_ren x2 (cenv_shift s2 (Ex xi sigma)))) (dcomp s (dcomp s2 (dcomp sigma D0)))
        Xc (cenv_shift s (cenv_ren x2 (cenv_shift s2 (Ex xi sigma)))) (dcomp s (dcomp s2 (dcomp sigma D0)))).
      { intros s; pose proof (HX1 xi sigma x2 (dcomp s s2)) as C.
        pose proof (cereg_ren x2 _ (cereg_shift (dcomp s s2) _ Gx)) as G3.
        pose proof (cereg_shift s _ G2) as G4.
        exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ G3 G3 G4 G4 (ceenv_ren_shift _ _ _ _ Gx) (dcomp_assoc _ _ _) (ceenv_ren_shift _ _ _ _ Gx) (dcomp_assoc _ _ _) C). }
      assert (Cm : cteq l (ty_ren S Xc) (cenv_ren x2 (cenv_shift s2 (ccons x (Ex xi sigma)))) (dcomp s2 (dcomp sigma D0))
        Xc (cenv_ren x2 (cenv_shift s2 (Ex xi sigma))) (dcomp s2 (dcomp sigma D0))).
      { apply (proj2 (cteq_ty_ren_l _ _ _ _ _ _ _ _ G2c G2)); exact (HX1 xi sigma x2 s2). }
      assert (Gb3 : gl l Xc (cenv_ren x2 (cenv_shift s2 (Ex xi sigma))) (dcomp s2 (dcomp sigma D0)) D2 X2 b2 y).
      { refine (gl_along _ _ _ _ _ _ _ _ _ _ _ _ _ G2c G2 Cm (proj1 (cper_teq _ _ _ _ _ _ _ _ _ G2c G2 Cm) Hy) _ Gb2).
        intros s; destruct (HC s) as (R & Dt).
        exact (glu_of_teq _ _ _ _ _ _ _ _ Dt (cereg_shift _ _ G2) (cereg_shift _ _ G2)). }
      pose proof (gty_rel_later _ _ _ _ _ _ _ _ Gx Hx2 RX1) as RX2.
      pose proof (gty_later _ _ _ _ _ _ _ _ _ Gx Hx2 HD2 (gty_later _ _ _ _ _ _ _ _ _ Gr Hxi HD GX)) as GX2.
      pose proof (gl_ren _ x2 _ _ _ _ _ _ _ _ (cereg_shift s2 _ Gx) Hx2 HD2 (gl_dsubst _ s2 _ _ _ _ _ _ _ Gx Rx Gb)) as Gb1.
      pose proof (gtie_later _ _ _ _ _ _ _ Hx2 Rx Yb) as Yb1.
      exact (gcontr_path _ _ _ _ _ _ _ _ _ _ _ _ _ G2 (cereg_ccons _ _ Ry G2c) (creg_ren _ _ (creg_shift _ _ Rx)) Ry HD2
        (fun k => comp_eq_refl _) (comp_eq_refl _) (comp_eq_refl _) HC GX2 RX2 Gb1 Yb1 Gb3 Yb2 WX Rel4 (DB2 x2 s2 y Hy)).
Qed.
End Contr.

(** * Examples *)

(** The contractibility of the booleans, read at its closure. *)
Example gcontr_of_bool l X E0 D0 Gamma P Q : cereg E0 -> wf_ty [] Gamma (contractible X) ->
  gty l TBool E0 D0 Gamma X -> gty_rel Gamma X TBool E0 D0 ->
  gty_rel Gamma (contractible X) (contractible TBool) E0 D0 ->
  (forall xi s, cteq l TBool (cenv_ren xi (cenv_shift s E0)) (dcomp s D0) TBool (cenv_ren xi (cenv_shift s E0)) (dcomp s D0)) ->
  glu l (contractible TBool) E0 D0 P Q -> P Gamma (contractible X).
Proof. intros; eapply gcontr_of; eassumption. Qed.
