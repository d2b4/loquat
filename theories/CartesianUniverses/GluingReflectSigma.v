(** Reflection and reification for C4's gluing family (GluingReflectBase.v)
    at a Σ type, given them at its parts. Reflection of a neutral pair: its
    projections are the neutrals [fst] and [snd] ([no_fst], [no_snd]), the
    second at any argument pointwise equal to the renamed first projection.
    Reification: the projections are reified at the parts, the second through
    [gl_snd], and the model's readback gives the [pair] ([nf_pair]). Part
    (n4c5c1) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingReflection.v (CartesianCircle),
    whose cases at Σ it restates over the clauses of GluingClauses.v.
    Departure: the readback of a pair is read through the model's ([crb_pair],
    [crb_unique]), not inverted, since a computation's readings are by fuel.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingTieLaws,
    CartesianUniverses.GluingReflectVar,
    CartesianUniverses.ContextLaws, CartesianUniverses.GluingAgreeParts,
    CartesianUniverses.GluingConvParts, CartesianUniverses.GluingPartsElim,
    CartesianUniverses.NbeCperStat, CartesianUniverses.NbeGlueCodes,
    CartesianUniverses.NbeKanElLeft, CartesianUniverses.NbeNeApp, CartesianUniverses.NbeNePair,
    CartesianUniverses.NbeRbPi, CartesianUniverses.NbeRbSigma,
    CartesianUniverses.NbeRenLaws, CartesianUniverses.NbeSemSigmaRel,
    CartesianUniverses.NbeShiftLaws, CartesianUniverses.NbeSubst,
    CartesianUniverses.NbeSubstWk, CartesianUniverses.NfOfRen,
    CartesianUniverses.Presupposition, CartesianUniverses.ReadingLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianUniverses Require Export GluingReflectVar.
From Loquat.CartesianUniverses Require Import GluingTieLaws ContextLaws GluingAgreeParts GluingConvParts GluingPartsElim NbeCperStat
  NbeGlueCodes NbeKanElLeft NbeNeApp NbeNePair NbeRbPi NbeRbSigma NbeRenLaws NbeSemSigmaRel NbeShiftLaws NbeSubst NbeSubstWk NfOfRen
  Presupposition ReadingLaws.
Import ListNotations.

(** * The model at a Σ type, renamed *)

(** The relation at a Σ type holds of the projections at each renaming. *)
Lemma cper_sigma_ren A B rho delta c xi : cereg rho -> cper (TSigma A B) rho delta c c ->
  cper A (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta) (cren xi (cfst c)) (cren xi (cfst c)) /\
  forall x, cper A (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta) x x -> comp_eq x (cren xi (cfst c)) ->
    cper B (ccons x (cenv_ren xi (cenv_shift dvar rho))) (dcomp dvar delta) (cren xi (csnd c)) (cren xi (csnd c)).
Proof.
  intros Gr (l & R & D & Hc).
  inversion D as [| | | | ? ? ? ? ? ? ? ? RA0 RB0 RA RB ? HA0 HB0 HA HB Hn HR | | | | | | | ]; subst.
  apply HR in Hc; destruct Hc as (_ & _ & Rf0 & Rs0 & _).
  assert (Rr := cereg_ren xi _ (cereg_shift dvar _ Gr)).
  assert (Es : ceenv (cenv_ren xi rho) (cenv_ren xi (cenv_shift dvar rho)))
    by exact (ceenv_ren _ _ _ (ceenv_sym _ _ (ceenv_shift_dvar _ Gr))).
  assert (Sd := seq_sym _ _ (dcomp_id_l delta)).
  split.
  - refine (proj2 (cper_iff l _ _ _ _ _ _ _ _ _ Rr Rr (HA xi dvar)) _).
    exact (teq_rel_ren_move l _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HA0 (HA xi dvar) Gr Gr Rr Rr Es Sd Es Sd Rf0).
  - intros x Hx Ex.
    pose proof (proj1 (cper_iff l _ _ _ _ _ _ _ _ _ Rr Rr (HA xi dvar)) Hx) as Rx.
    pose proof (proj1 (cper_reg _ _ _ _ _ Hx)) as Rg.
    pose proof (proj1 (cper_reg _ _ _ _ _ (proj2 (cper_iff l _ _ _ _ _ _ _ _ _ Gr Gr HA0) Rf0))) as Rf.
    assert (Gc := cereg_ccons _ _ Rg Rr); assert (Gf := cereg_ccons _ _ Rf Gr).
    assert (Ec : ceenv (cenv_ren xi (ccons (cfst c) rho)) (ccons x (cenv_ren xi (cenv_shift dvar rho))))
      by (intros [| k]; [exact (comp_eq_sym _ _ Ex) | exact (Es k)]).
    refine (proj2 (cper_iff l _ _ _ _ _ _ _ _ _ Gc Gc (HB xi dvar x x Rx)) _).
    exact (teq_rel_ren_move l _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (HB0 _ _ Rf0) (HB xi dvar x x Rx) Gf Gf Gc Gc Ec Sd Ec Sd Rs0).
Qed.

(** The variable, reflected at the first part. *)
Lemma cvar0_sigma A B rho delta c : cereg rho -> cper (TSigma A B) rho delta c c ->
  cper A (cenv_ren S (cenv_shift dvar rho)) (dcomp dvar delta)
    (cvar0 A (cenv_shift dvar rho) (dcomp dvar delta)) (cvar0 A (cenv_shift dvar rho) (dcomp dvar delta)).
Proof.
  intros Gr (l & R & D & _).
  inversion D as [| | | | ? ? ? ? ? ? ? ? RA0 RB0 RA RB ? HA0 HB0 HA HB Hn HR | | | | | | | ]; subst.
  exact (cper_creflect l _ _ _ _ (cereg_ren S _ (cereg_shift _ _ Gr)) (nterm_var 0) (ex_intro _ _ (HA S dvar))).
Qed.

(** * Readings of a neutral pair *)

Lemma rcof_cfst_ne A B rho delta c e : cereg rho -> creg c ->
  rcof (fun m => c m dvar) (fun m => reflect m (TSigma A B) (cat rho m) delta e) ->
  rcof (fun m => cfst c m dvar) (fun m => reflect m A (cat rho m) delta (fst e)).
Proof.
  intros Gr (Mc & _) Hq; pose proof (cereg_mono _ Gr) as M.
  refine (rcof_trans _ _ _ _ (rcof_vfst_ne _ _ _ _ _ M)).
  apply rcof_fst; [intros m m' Hl; apply Mc, Hl | intros m m' Hl; apply rle_ne; [intros k; apply M, Hl | apply seq_refl] |].
  exact (rcof_trans _ _ _ Hq (rcof_reflect_sigma _ _ _ _ _ M)).
Qed.

(** The second projection, renamed, reads the neutral's at any argument
    pointwise equal to the renamed first projection. *)
Lemma rcof_csnd_ne A B rho delta c e xi x : cereg rho -> creg c -> creg x -> comp_eq x (cren xi (cfst c)) ->
  rcof (fun m => c m dvar) (fun m => reflect m (TSigma A B) (cat rho m) delta e) ->
  rcof (fun m => cren xi (csnd c) m dvar)
    (fun m => reflect m B (cat (ccons x (cenv_ren xi (cenv_shift dvar rho))) m) (dcomp dvar delta) (snd (tm_ren xi e))).
Proof.
  intros Gr Rc Rx Ex Hq; pose proof (cereg_ren xi _ Gr) as Gx; pose proof (cereg_mono _ Gx) as M.
  pose proof (creg_ren xi _ Rc) as Rd; destruct Rd as (Md & Vd).
  assert (Rf : creg (comp_shift dvar (cfst (cren xi c))))
    by exact (creg_shift _ _ (creg_fst _ (creg_ren xi _ Rc))).
  assert (Hf1 : rcof (fun m => cren xi c m dvar) (fun m => RNe (TSigma A B) (cat (cenv_ren xi rho) m) delta (tm_ren xi e))).
  { exact (rcof_trans _ _ _ (rcof_ren xi _ _ Hq) (rcof_ren xi _ _ (rcof_reflect_sigma _ _ _ _ _ (cereg_mono _ Gr)))). }
  assert (Mg : forall m m', m <= m' -> rle (RNe (TSigma A B) (cat (cenv_ren xi rho) m) delta (tm_ren xi e))
                                       (RNe (TSigma A B) (cat (cenv_ren xi rho) m') delta (tm_ren xi e)))
    by (intros m m' Hl; apply rle_ne; [intros k; apply M, Hl | apply seq_refl]).
  refine (rcof_trans _ _ _ (rcof_req _ _ (fun m => comp_eq_ren_snd xi c m dvar)) _).
  refine (rcof_trans _ _ _ (rcof_snd _ _ (fun m => comp_shift dvar (cfst (cren xi c)) m) (fun m => comp_shift dvar (cfst (cren xi c)) m)
    (fun m m' Hl => Md _ _ Hl dvar) Mg
    (fun m m' Hl => proj1 Rf _ _ Hl) (fun m m' Hl => proj1 Rf _ _ Hl) Hf1) _).
  refine (rcof_trans _ _ _ (rcof_vsnd_ne _ _ _ _ _ _ M (proj1 Rf)) _).
  apply rcof_req; intros m; apply req_reflect; [| exact (seq_sym _ _ (dcomp_id_l _))].
  intros k s; refine (ceenv_ccons _ _ _ _ _ (ceenv_ren _ _ _ (ceenv_sym _ _ (ceenv_shift_dvar _ Gr))) k m s).
  refine (comp_eq_trans _ _ _ (comp_eq_shift_dvar _ (creg_fst _ (creg_ren xi _ Rc))) _).
  exact (comp_eq_trans _ _ _ (comp_eq_sym _ _ (comp_eq_ren_fst xi c)) (comp_eq_sym _ _ Ex)).
Qed.

(** * The case at Σ *)

Lemma grr_sigma l A B rho delta PA EA PB EB : cereg rho ->
  (forall xi s, glu l A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PA xi s) (EA xi s)) ->
  (forall xi s x, cper A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) x x ->
     glu l B (ccons x (cenv_ren xi (cenv_shift s rho))) (dcomp s delta) (PB xi s x) (EB xi s x)) ->
  (forall xi s, grr A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PA xi s) (EA xi s)) ->
  (forall xi s x, cper A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) x x ->
     grr B (ccons x (cenv_ren xi (cenv_shift s rho))) (dcomp s delta) (PB xi s x) (EB xi s x)) ->
  grr (TSigma A B) rho delta (gpair_ty TSigma A rho delta PA EA PB (TSigma A B)) (gsigma_tm A B rho delta PA EA PB EB).
Proof.
  intros Gr HA HB RA RB.
  assert (RA1 := fun xi s => proj1 (RA xi s)).
  assert (Gi := cereg_ren (fun n => n) _ (cereg_shift dvar _ Gr)).
  (* The normal types of the parts. *)
  assert (Parts : forall Gamma T T1 T2 c, wf_ctx [] Gamma -> cper (TSigma A B) rho delta c c ->
    tyof (TSigma A B) rho delta Gamma T -> ty_eq [] Gamma T (TSigma T1 T2) -> gfam A rho delta PA EA PB Gamma T1 T2 ->
    exists NA NB, nfty_of Gamma T1 NA /\ nfty_of (T1 :: Gamma) T2 NB /\ nbety Gamma (TSigma T1 T2) (TSigma NA NB)).
  { intros Gamma T T1 T2 c Wc Hc Ht EqT Hf.
    destruct (wf_sigma_inv _ _ _ _ (proj2 (ty_eq_wf_ty _ _ _ _ EqT))) as [W1 _].
    pose proof (C_cons _ _ _ Wc W1) as Wc1.
    pose proof (cvar0_sigma _ _ _ _ _ Gr Hc) as Px.
    pose proof (gout_var _ _ _ _ _ _ _ _ _ Gr RA1 Px Wc1 Hf) as Hv.
    destruct (gsigma_parts _ _ A B rho delta PA EA PB EB Gamma T1 T2 Gr Wc HA HB Px Hv Hf (tyof_conv _ _ _ _ _ _ Ht EqT))
      as (NA & NB & _ & Na & Nb & Nq).
    exists NA, NB; exact (conj Na (conj Nb Nq)). }
  split.
  - intros Gamma T u e c (Ht & T1 & T2 & EqT & Hf) He Hc Hq.
    pose proof (proj1 (cper_reg _ _ _ _ _ Hc)) as Rc.
    pose proof (ne_of_typed _ _ _ _ He) as Tu.
    pose proof (has_ty_wf_ctx _ _ _ _ Tu) as Wc.
    destruct (Parts Gamma T T1 T2 c Wc Hc Ht EqT Hf) as (NA & NB & Na & Nb & Nq).
    pose proof (ne_of_ty _ _ _ _ _ He EqT) as He1.
    assert (Gd := fun xi => proj1 (cper_sigma_ren A B rho delta c xi Gr Hc)).
    split; [exact (conj Rc (conj Tu Ht)) |].
    exists T1, T2; split; [exact EqT | split; [exact Hf | split; [exact Gd | split]]].
    + assert (Hxi0 : ren_ok (fun n => n) (dctx dvar Gamma) Gamma) by (rewrite dctx_id; apply ren_ok_id).
      pose proof (proj1 (proj2 Hf dvar _ _ Hxi0 Wc)) as Pa; rewrite ty_ren_id, ty_dsubst_id in Pa.
      refine (proj1 (RA _ dvar) _ _ _ (fst e) _ Pa (no_fst _ _ _ _ _ _ _ He1 Na Nb Nq) (gsigma_guard _ _ _ _ Gr Rc Gd) _).
      refine (rcof_trans _ _ _ (rcof_cfst_ne _ B _ _ _ _ Gr Rc Hq) _).
      apply rcof_req; intros m; apply req_reflect; [| exact (seq_sym _ _ (dcomp_id_l _))].
      intros k s; exact (ceenv_sym _ _ (ceenv_ren_id_shift _ Gr) k m s).
    + intros xi Delta Hxi Wd x Hx Ex Hb Hy.
      pose proof (proj1 (cper_reg _ _ _ _ _ Hx)) as Rx.
      pose proof (proj1 nf_of_ren_all _ _ _ _ He1 xi Delta Hxi Wd) as He'; cbn [ty_ren] in He'.
      pose proof (proj1 (proj2 (proj2 nf_of_ren_all)) _ _ _ Na xi Delta Hxi Wd) as Na'.
      pose proof (proj1 (proj2 (proj2 nf_of_ren_all)) _ _ _ Nb (up_ren xi) (ty_ren xi T1 :: Delta)
        (ren_ok_up _ _ _ _ Hxi) (C_cons _ _ _ Wd (nfty_of_wf _ _ _ Na'))) as Nb'.
      pose proof (nbety_ren _ _ _ _ _ Hxi (proj2 (ty_eq_wf_ty _ _ _ _ EqT)) Nq) as Nq'; cbn [ty_ren] in Nq'.
      assert (Hxi0 : ren_ok xi (dctx dvar Gamma) Delta) by (rewrite dctx_id; exact Hxi).
      pose proof (proj2 (proj2 Hf dvar xi Delta Hxi0 Wd) (fst (tm_ren xi u)) x Hx) as HP.
      rewrite !ty_dsubst_id in HP; specialize (HP Hb Hy).
      exact (proj1 (RB xi dvar x Hx) _ _ _ (snd (tm_ren xi e)) _ HP (no_snd _ _ _ _ _ _ _ He' Na' Nb' Nq')
        (proj2 (cper_sigma_ren A B rho delta c xi Gr Hc) x Hx Ex) (rcof_csnd_ne A B _ _ _ _ xi x Gr Rc Rx Ex Hq)).
  - intros l' Gamma T u c t0 ((Rc & Tu & Ht) & T1 & T2 & EqT & Hf & Gd & H1 & H2) Gc Hy Hc Hd.
    pose proof (has_ty_wf_ctx _ _ _ _ Tu) as Wc.
    destruct (Parts Gamma T T1 T2 c Wc Hc Ht EqT Hf) as (NA & NB & Na & Nb & Nq).
    assert (HAl := fun xi s => glu_cumu l _ _ _ _ _ _ (Nat.le_max_l l l') (HA xi s)).
    assert (HBl := fun xi s x H => glu_cumu l _ _ _ _ _ _ (Nat.le_max_l l l') (HB xi s x H)).
    pose proof (gl_cumu l' _ _ _ _ _ _ _ _ (Nat.le_max_r l l') Gc) as Gc'.
    pose proof (gl_fst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Rc HAl HBl Hf Gc') as F1.
    pose proof (gtie_fst _ _ _ _ _ _ EqT Rc Hy) as Yf.
    pose proof (gl_snd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Rc HAl HBl Hf Gc' Yf) as F2.
    pose proof (gsigma_guard _ _ _ _ Gr Rc Gd) as C1.
    pose proof (proj1 (cper_reg _ _ _ _ _ C1)) as Rf.
    assert (Gf := cereg_ccons _ _ Rf Gi).
    assert (C2 : cper B (ccons (cfst c) (cenv_ren (fun n => n) (cenv_shift dvar rho))) (dcomp dvar delta) (csnd c) (csnd c)).
    { pose proof (proj2 (cper_sigma_ren A B rho delta c (fun n => n) Gr Hc) _ C1 (comp_eq_sym _ _ (comp_eq_ren_id _))) as C.
      exact (cper_ext _ _ _ _ _ _ _ Gf (comp_eq_ren_id _) (comp_eq_ren_id _) (creg_snd _ Rc) (creg_snd _ Rc) C). }
    destruct (cper_crb_self _ _ _ _ Gi C1) as (t1 & Ct1).
    destruct (cper_crb_self _ _ _ _ Gf C2) as (t2 & Ct2).
    pose proof (proj2 (RA _ dvar) _ _ _ _ _ _ H1 F1 Yf C1 Ct1) as N1.
    (* The clause's second projection, read at the identity. *)
    assert (Hv : gout EA (fun n => n) dvar Gamma (ty_ren (fun n => n) T1) (fst (tm_ren (fun n => n) u)) (cfst c)).
    { rewrite ty_ren_id, tm_ren_id; exact (gout_of_gl _ _ _ _ _ _ _ _ _ _ _ _ Gr HAl F1). }
    assert (Yv : gtie Gamma (ty_ren (fun n => n) T1) (fst (tm_ren (fun n => n) u)) (cfst c))
      by (rewrite ty_ren_id, tm_ren_id; exact Yf).
    pose proof (H2 _ _ (ren_ok_id _) Wc _ C1 (comp_eq_sym _ _ (comp_eq_ren_id _)) Hv Yv) as H2'.
    rewrite tm_ren_id, ty_ren_up_id in H2'.
    pose proof (glu_tm_comp _ _ _ _ _ _ _ _ _ _ _ (HB _ dvar _ C1) Gf (creg_snd _ Rc) (comp_eq_ren_id _) H2') as E2.
    pose proof (gtie_snd _ _ _ _ _ _ (proj2 (wf_sigma_inv _ _ _ _ (proj2 (ty_eq_wf_ty _ _ _ _ EqT))))
      (T_fst _ _ _ _ _ (T_conv _ _ _ _ _ Tu EqT)) EqT Rc Hy) as Ys.
    pose proof (proj2 (RB _ dvar _ C1) _ _ _ _ _ _ E2 F2 Ys C2 Ct2) as N2.
    assert (Cl : crb (TSigma A B) rho delta c (pair t1 t2)).
    { apply (crb_pair _ _ _ _ _ _ _ Gr Rc).
      - exact (crb_move _ _ _ _ _ _ _ _ (ceenv_ren_id_shift _ Gr) (dcomp_id_l _) (comp_eq_refl _) Ct1).
      - exact (crb_move _ _ _ _ _ _ _ _ (ceenv_ccons _ _ _ _ (comp_eq_refl _) (ceenv_ren_id_shift _ Gr)) (dcomp_id_l _)
          (comp_eq_refl _) Ct2). }
    rewrite (crb_unique _ _ _ _ _ _ (cereg_mono _ Gr) (proj1 Rc) Hd Cl).
    refine (nf_of_ty _ _ _ _ _ _ (TE_sym _ _ _ _ EqT)).
    exact (nf_pair _ _ _ _ _ _ _ _ (T_conv _ _ _ _ _ Tu EqT) Na Nb Nq N1 N2).
Qed.

(** * Examples *)

(** Reification at Σ reads the two projections: the model's [crb_pair] gives a
    [pair]. *)
Example crb_pair_shape A B rho delta c t u : cereg rho -> creg c ->
  crb A rho delta (cfst c) t -> crb B (ccons (cfst c) rho) delta (csnd c) u ->
  crb (TSigma A B) rho delta c (pair t u).
Proof. apply crb_pair. Qed.
