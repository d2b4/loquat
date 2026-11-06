(** Reflection and reification for C4's gluing family (GluingReflectBase.v)
    at a Π type, given them at its parts. Reflection of a neutral function:
    its application is the neutral [app], at the family's instance, with the
    argument reified at the domain ([no_app]); the parts' normal types come
    from the variable glued at the domain (GluingReflectVar.v). Reification:
    the function applied to the variable is reified at the family, and the
    model's readback gives the [lam] ([nf_lam]). Part (n4c5b) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingReflection.v (CartesianCircle),
    whose cases at Π it restates over the clauses of GluingClauses.v.
    Departure: the readback of a function is read through the model's
    ([crb_lam], [crb_unique]), not inverted, since a computation's readings
    are by fuel.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingTieLaws,
    CartesianUniverses.GluingReflectVar,
    CartesianUniverses.ContextLaws, CartesianUniverses.GluingConvParts,
    CartesianUniverses.GluingPartsElim, CartesianUniverses.NbeCperStat, CartesianUniverses.NbeKanElLeft,
    CartesianUniverses.NbeKanPiLaws, CartesianUniverses.NbeNeApp,
    CartesianUniverses.NbeRbPi, CartesianUniverses.NbeReflectPi,
    CartesianUniverses.NbeShiftLaws,
    CartesianUniverses.NbeSubst, CartesianUniverses.NbeSubstWk,
    CartesianUniverses.NfOfRen, CartesianUniverses.Presupposition,
    CartesianUniverses.ReadingLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianUniverses Require Export GluingReflectVar.
From Loquat.CartesianUniverses Require Import GluingTieLaws ContextLaws GluingConvParts GluingPartsElim NbeCperStat NbeKanElLeft NbeKanPiLaws NbeNeApp
  NbeRbPi NbeReflectPi NbeShiftLaws NbeSubst NbeSubstWk NfOfRen Presupposition ReadingLaws.
Import ListNotations.

Lemma cper_pi_ap_id A B rho delta c xi x : cereg rho ->
  cper (TPi A B) rho delta c c ->
  cper A (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta) x x ->
  cper B (ccons x (cenv_ren xi (cenv_shift dvar rho))) (dcomp dvar delta) (capp (cren xi c) x) (capp (cren xi c) x).
Proof.
  intros Gr Hc Hx.
  pose proof (proj1 (cper_reg _ _ _ _ _ Hc)) as Rc; pose proof (proj1 (cper_reg _ _ _ _ _ Hx)) as Rx.
  assert (G : cereg (ccons x (cenv_ren xi (cenv_shift dvar rho)))) by exact (cereg_ccons _ _ Rx (cereg_ren _ _ (cereg_shift _ _ Gr))).
  assert (Ec : comp_eq (capp (cren xi (comp_shift dvar c)) x) (capp (cren xi c) x))
    by exact (comp_eq_app _ _ _ _ (comp_eq_ren _ _ _ (comp_eq_shift_dvar _ Rc)) (comp_eq_refl _)).
  assert (Ra : creg (capp (cren xi c) x)) by exact (creg_app _ _ (creg_ren _ _ Rc) Rx).
  exact (cper_ext _ _ _ _ _ _ _ G Ec Ec Ra Ra (cper_pi_ap _ _ _ _ _ _ _ _ _ _ Gr Hc Hx)).
Qed.

Lemma grr_pi l A B rho delta PA EA PB EB : cereg rho ->
  (forall xi s, glu l A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PA xi s) (EA xi s)) ->
  (forall xi s x, cper A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) x x ->
     glu l B (ccons x (cenv_ren xi (cenv_shift s rho))) (dcomp s delta) (PB xi s x) (EB xi s x)) ->
  (forall xi s, grr A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PA xi s) (EA xi s)) ->
  (forall xi s x, cper A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) x x ->
     grr B (ccons x (cenv_ren xi (cenv_shift s rho))) (dcomp s delta) (PB xi s x) (EB xi s x)) ->
  grr (TPi A B) rho delta (gpair_ty TPi A rho delta PA EA PB (TPi A B)) (gpi_tm A B rho delta PA EA PB EB).
Proof.
  intros Gr HA HB RA RB.
  assert (RA1 := fun xi s => proj1 (RA xi s)).
  (* What both directions read of the parts. *)
  assert (Parts : forall Gamma T T1 T2 c, wf_ctx [] Gamma -> cper (TPi A B) rho delta c c ->
    tyof (TPi A B) rho delta Gamma T -> ty_eq [] Gamma T (TPi T1 T2) -> gfam A rho delta PA EA PB Gamma T1 T2 ->
    wf_ty [] Gamma T1 /\ wf_ctx [] (T1 :: Gamma) /\
    cper A (cenv_ren S (cenv_shift dvar rho)) (dcomp dvar delta)
      (cvar0 A (cenv_shift dvar rho) (dcomp dvar delta)) (cvar0 A (cenv_shift dvar rho) (dcomp dvar delta)) /\
    gout EA S dvar (T1 :: Gamma) (ty_ren S T1) (var 0) (cvar0 A (cenv_shift dvar rho) (dcomp dvar delta)) /\
    exists NA NB, nfty_of Gamma T1 NA /\ nfty_of (T1 :: Gamma) T2 NB /\ nbety Gamma (TPi T1 T2) (TPi NA NB)).
  { intros Gamma T T1 T2 c Wc Hc Ht EqT Hf.
    pose proof (proj2 (ty_eq_wf_ty _ _ _ _ EqT)) as Wp.
    destruct (wf_pi_inv _ _ _ _ Wp) as [W1 _].
    pose proof (C_cons _ _ _ Wc W1) as Wc1.
    pose proof (cvar0_pi _ _ _ _ _ Gr Hc) as Px.
    pose proof (gout_var _ _ _ _ _ _ _ _ _ Gr RA1 Px Wc1 Hf) as Hv.
    split; [exact W1 | split; [exact Wc1 | split; [exact Px | split; [exact Hv |]]]].
    destruct (gpi_parts _ _ A B rho delta PA EA PB EB Gamma T1 T2 Gr Wc HA HB Px Hv Hf (tyof_conv _ _ _ _ _ _ Ht EqT))
      as (NA & NB & _ & Na & Nb & Nq).
    exists NA, NB; exact (conj Na (conj Nb Nq)). }
  split.
  - intros Gamma T u e c (Ht & T1 & T2 & EqT & Hf) He Hc Hq.
    pose proof (proj1 (cper_reg _ _ _ _ _ Hc)) as Rc.
    pose proof (ne_of_typed _ _ _ _ He) as Tu.
    destruct (Parts Gamma T T1 T2 c (has_ty_wf_ctx _ _ _ _ Tu) Hc Ht EqT Hf)
      as (W1 & Wc1 & _ & _ & NA & NB & Na & Nb & Nq).
    split; [exact (conj Rc (conj Tu Ht)) |].
    exists T1, T2; split; [exact EqT | split; [exact Hf |]].
    intros xi Delta Hxi Wd b x Hx Hb Hy.
    pose proof (proj1 (cper_reg _ _ _ _ _ Hx)) as Rx.
    assert (Gx : cereg (cenv_ren xi (cenv_shift dvar rho))) by exact (cereg_ren _ _ (cereg_shift _ _ Gr)).
    pose proof (proj1 nf_of_ren_all _ _ _ _ (ne_of_ty _ _ _ _ _ He EqT) xi Delta Hxi Wd) as He'; cbn [ty_ren] in He'.
    pose proof (proj1 (proj2 (proj2 nf_of_ren_all)) _ _ _ Na xi Delta Hxi Wd) as Na'.
    pose proof (nfty_of_wf _ _ _ Na') as W1'.
    pose proof (proj1 (proj2 (proj2 nf_of_ren_all)) _ _ _ Nb (up_ren xi) (ty_ren xi T1 :: Delta)
      (ren_ok_up _ _ _ _ Hxi) (C_cons _ _ _ Wd W1')) as Nb'.
    pose proof (nbety_ren _ _ _ _ _ Hxi (proj2 (ty_eq_wf_ty _ _ _ _ EqT)) Nq) as Nq'; cbn [ty_ren] in Nq'.
    destruct (cper_crb_self _ _ _ _ Gx Hx) as (t & Ct).
    assert (Nt : nf_of Delta (ty_ren xi T1) b t)
      by exact (proj2 (RA xi dvar) l _ _ _ _ _ (gout_self _ _ _ _ _ _ _ _ _ _ _ Gr Rx HA Hb)
        (gl_of_gout _ _ _ _ _ _ _ _ _ _ _ _ Gr HA Hb) Hy Hx Ct).
    assert (Hxi0 : ren_ok xi (dctx dvar Gamma) Delta) by (rewrite dctx_id; exact Hxi).
    pose proof (proj2 (proj2 Hf dvar xi Delta Hxi0 Wd) b x Hx) as HP.
    rewrite !ty_dsubst_id in HP; specialize (HP Hb Hy).
    refine (proj1 (RB xi dvar x Hx) _ _ _ (app (tm_ren xi e) t) _ HP
      (no_app _ _ _ _ _ _ _ _ _ He' Na' Nb' Nq' Nt) (cper_pi_ap_id _ _ _ _ _ _ _ Gr Hc Hx) _).
    assert (Hf1 : rcof (fun m => cren xi c m dvar)
                    (fun m => RNe (TPi A B) (cat (cenv_ren xi rho) m) delta (tm_ren xi e))).
    { refine (rcof_trans _ _ _ (rcof_ren xi _ _ Hq) (rcof_ren xi _ _ (rcof_reflect_pi _ _ _ _ _ (cereg_mono _ Gr)))). }
    assert (Cu : crb A (cenv_ren xi rho) delta (comp_shift dvar x) t).
    { refine (crb_move _ _ _ _ _ _ _ _ (ceenv_ren _ _ _ (ceenv_shift_dvar _ Gr)) (dcomp_id_l _)
        (comp_eq_sym _ _ (comp_eq_shift_dvar _ Rx)) Ct). }
    refine (rcof_trans _ _ _ (rcof_capp_ne _ _ _ _ _ _ _ _ _ (creg_ren _ _ Rc) Rx (cereg_ren _ _ Gr) Hf1 Cu) _).
    apply rcof_req; intros m; apply req_reflect; [| exact (seq_sym _ _ (dcomp_id_l _))].
    intros k s.
    exact (ceenv_ccons _ _ _ _ (comp_eq_shift_dvar _ Rx) (ceenv_ren _ _ _ (ceenv_sym _ _ (ceenv_shift_dvar _ Gr))) k m s).
  - intros l' Gamma T u c t0 ((Rc & Tu & Ht) & T1 & T2 & EqT & Hf & Hb) Gc Hy Hc Hd.
    destruct (Parts Gamma T T1 T2 c (has_ty_wf_ctx _ _ _ _ Tu) Hc Ht EqT Hf)
      as (W1 & Wc1 & Px & Hv & NA & NB & Na & Nb & Nq).
    pose proof (proj1 (cper_reg _ _ _ _ _ Px)) as Rx.
    assert (Hv0 : gtie (T1 :: Gamma) (ty_ren S T1) (var 0) (cvar0 A (cenv_shift dvar rho) (dcomp dvar delta))).
    { exact (gtie_var0 _ _ _ _ _ (cereg_shift dvar _ Gr) (gty_rel_eenv _ _ _ _ _ _ _ Gr (cereg_shift dvar _ Gr)
        (ceenv_sym _ _ (ceenv_shift_dvar _ Gr)) (seq_sym _ _ (dcomp_id_l _)) (proj1 Hf))). }
    pose proof (Hb S _ (ren_ok_shift _ _) Wc1 _ _ Px Hv Hv0) as Hs.
    rewrite ty_subst1_var0_shift in Hs.
    pose proof (cper_pi_ap_id _ _ _ _ _ _ _ Gr Hc Px) as Pa.
    destruct (cper_crb_self _ _ _ _ (cereg_ccons _ _ Rx (cereg_ren _ _ (cereg_shift _ _ Gr))) Pa) as (t' & Ct).
    pose proof (gl_pi_app (max l l') _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Rc
      (fun xi s => glu_cumu l _ _ _ _ _ _ (Nat.le_max_l l l') (HA xi s))
      (fun xi s x H => glu_cumu l _ _ _ _ _ _ (Nat.le_max_l l l') (HB xi s x H)) Hf
      (gl_cumu l' _ _ _ _ _ _ _ _ (Nat.le_max_r l l') Gc) S _ (ren_ok_shift _ _) Wc1 _ _ Px Hv Hv0) as Gs.
    rewrite ty_subst1_var0_shift in Gs.
    pose proof (ty_eq_ren _ _ _ _ _ _ (ren_ok_shift _ _) Wc1 EqT) as EqS; cbn [ty_ren] in EqS.
    pose proof (gtie_app _ _ _ _ _ (var 0) _ _ (proj2 (wf_pi_inv _ _ _ _ (proj2 (ty_eq_wf_ty _ _ _ _ EqS))))
      (T_var _ _ _ _ Wc1 (in_here _ _)) EqS (creg_ren _ _ Rc) Rx (gtie_ren _ _ _ _ _ _ Rc (ren_ok_shift _ _) Hy) Hv0) as Ha.
    rewrite ty_subst1_var0_shift in Ha.
    pose proof (proj2 (RB S dvar _ Px) _ _ _ _ _ _ Hs Gs Ha Pa Ct) as Nt.
    assert (Cl : crb (TPi A B) rho delta c (lam t')).
    { apply (crb_lam _ _ _ _ _ _ Gr Rc).
      refine (crb_move _ _ _ _ _ _ _ _ (ceenv_refl _) (seq_refl _) _ Ct).
      exact (comp_eq_app _ _ _ _ (comp_eq_ren _ _ _ (comp_eq_sym _ _ (comp_eq_shift_dvar _ Rc))) (comp_eq_refl _)). }
    rewrite (crb_unique _ _ _ _ _ _ (cereg_mono _ Gr) (proj1 Rc) Hd Cl).
    refine (nf_of_ty _ _ _ _ _ _ (TE_sym _ _ _ _ EqT)).
    exact (nf_lam _ _ _ _ _ _ _ (T_conv _ _ _ _ _ Tu EqT) Na Nb Nq Nt).
Qed.

(** * Examples *)

(** Reification at Π reads the family applied to the variable: the model's
    [crb_lam] gives a [lam]. *)
Example crb_lam_shape A B rho delta c u : cereg rho -> creg c ->
  crb B (ccons (creflect A (cenv_ren S (cenv_shift dvar rho)) (dcomp dvar delta) (var 0))
           (cenv_ren S (cenv_shift dvar rho))) (dcomp dvar delta)
    (capp (cren S (comp_shift dvar c)) (creflect A (cenv_ren S (cenv_shift dvar rho)) (dcomp dvar delta) (var 0)))
    u -> crb (TPi A B) rho delta c (lam u).
Proof. apply crb_lam. Qed.
