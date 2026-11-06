(** A term glued at a Π, Σ or path type of C4's gluing family (Gluing.v) is
    glued at the type's parts named at one stage, at every stage: each
    stage's clause names its own parts, which GluingPartsStage.v relates to
    those restaged. Part (n4c4b) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, for the clauses of GluingClauses.v.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingInversion,
    CartesianUniverses.GluingPartsStage, CartesianUniverses.NbeGlueCodes,
    CartesianUniverses.NbeKanBool,
    CartesianUniverses.NbeNeApp, CartesianUniverses.NbeRegular,
    CartesianUniverses.NbeShiftLaws, CartesianUniverses.Presupposition, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export GluingInversion GluingPartsStage.
From Loquat.CartesianUniverses Require Import NbeGlueCodes NbeKanBool NbeNeApp NbeRegular NbeShiftLaws Presupposition.
Import ListNotations.

(** * A clause at other parts *)

(** A Π clause's elimination holds at any parts with a [gfam]. *)
Lemma gpi_tm_parts l A B rho delta PA EA PB EB Gamma T u c S1 S2 : cereg rho ->
  (forall xi s, glu l A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PA xi s) (EA xi s)) ->
  (forall xi s x, cper A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) x x ->
     glu l B (ccons x (cenv_ren xi (cenv_shift s rho))) (dcomp s delta) (PB xi s x) (EB xi s x)) ->
  gfam A rho delta PA EA PB Gamma S1 S2 ->
  gpi_tm A B rho delta PA EA PB EB Gamma T u c ->
  forall xi Delta, ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
  forall b x, cper A (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta) x x ->
    gout EA xi dvar Delta (ty_ren xi S1) b x ->
    gtie Delta (ty_ren xi S1) b x ->
    EB xi dvar x Delta (ty_subst1 b (ty_ren (up_ren xi) S2)) (app (tm_ren xi u) b) (capp (cren xi c) x).
Proof.
  intros Gr HA HB Hg (_ & T1 & T2 & _ & Hf & Hb) xi Delta Hxi Wd b x Hx Hbx Hty.
  assert (Hxi0 : ren_ok xi (dctx dvar Gamma) Delta) by (rewrite dctx_id; exact Hxi).
  assert (Hbx0 : gout EA xi dvar Delta (ty_ren xi (ty_dsubst dvar S1)) b x) by (rewrite ty_dsubst_id; exact Hbx).
  assert (Hty0 : gtie Delta (ty_ren xi (ty_dsubst dvar S1)) b x) by (rewrite ty_dsubst_id; exact Hty).
  pose proof (gfam_cod_eq l A B rho delta PA EA PB EB Gamma T1 T2 S1 S2 Gr HA HB Hf Hg dvar xi Delta b x Hxi0 Wd Hx Hbx0 Hty0) as EQ.
  pose proof (gout_dom_conv l A rho delta PA EA PB Gamma T1 T2 S1 S2 Gr HA Hf Hg dvar xi Delta b x Hxi0 Wd Hbx0) as H0.
  pose proof (gfam_dom_eq l A rho delta PA EA PB Gamma T1 T2 S1 S2 Gr HA Hf Hg dvar xi Delta Hxi0 Wd) as ET.
  pose proof (gtie_ty _ _ _ _ _ (TE_sym _ _ _ _ ET) Hty0) as Ht1.
  rewrite ty_dsubst_id in H0, Ht1; rewrite !ty_dsubst_id in EQ.
  pose proof (Hb xi Delta Hxi Wd b x Hx H0 Ht1) as H.
  pose proof (cereg_ccons _ _ (proj1 (cper_reg _ _ _ _ _ Hx)) (cereg_ren xi _ (cereg_shift dvar _ Gr))) as R.
  exact (glu_tm_ty _ _ _ _ _ _ _ _ _ _ _ (HB xi dvar x Hx) R H EQ).
Qed.

(** * Glued at the parts *)

(** A term glued at a Π type: its application is glued at the second part
    at the argument. *)
Lemma gl_pi_app l A B rho delta PA EA PB EB Gamma T T1 T2 u c : cereg rho -> creg c ->
  (forall xi s, glu l A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PA xi s) (EA xi s)) ->
  (forall xi s x, cper A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) x x ->
     glu l B (ccons x (cenv_ren xi (cenv_shift s rho))) (dcomp s delta) (PB xi s x) (EB xi s x)) ->
  gfam A rho delta PA EA PB Gamma T1 T2 ->
  gl l (TPi A B) rho delta Gamma T u c ->
  forall xi Delta, ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
  forall b x, cper A (cenv_ren xi (cenv_shift dvar rho)) (dcomp dvar delta) x x ->
    gout EA xi dvar Delta (ty_ren xi T1) b x ->
    gtie Delta (ty_ren xi T1) b x ->
    gl l B (ccons x (cenv_ren xi (cenv_shift dvar rho))) (dcomp dvar delta) Delta
      (ty_subst1 b (ty_ren (up_ren xi) T2)) (app (tm_ren xi u) b) (capp (cren xi c) x).
Proof.
  intros Gr Gc HA HB Hf H xi Delta Hxi Wd b x Hx Hbx Hty t.
  destruct (H t) as (P' & E' & D' & He).
  destruct (glu_pi_inv _ _ _ _ _ _ _ _ D') as (PA' & EA' & PB' & EB' & HA' & HB' & _ & HE).
  apply HE in He.
  pose proof (proj1 (cper_reg _ _ _ _ _ Hx)) as Rx.
  pose proof (gfam_dsubst l A B rho delta t PA EA PB EB PA' EA' PB' EB' Gr HA HB HA' HB' Gamma T1 T2 Hf) as Hf'.
  pose proof (cper_stage A xi t rho delta x Gr Hx) as Hx'.
  pose proof (gout_stage l A rho delta t PA EA PA' EA' Gr HA HA' xi Delta _ b x Rx Hbx) as Hb'.
  pose proof (gtie_dsubst t _ _ _ _ Rx Hty) as Ht'.
  rewrite ty_dsubst_ren in Hb', Ht'.
  pose proof (gpi_tm_parts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cereg_shift t _ Gr) HA' HB' Hf' He xi _
    (ren_ok_dsubst t _ _ _ Hxi) (wf_ctx_dsubst t _ Wd) _ _ Hx' Hb' Ht') as HE'.
  pose proof (cereg_ccons _ _ (creg_shift t _ Rx) (cereg_ren xi _ (cereg_shift dvar _ (cereg_shift t _ Gr)))) as R1.
  pose proof (cereg_shift t _ (cereg_ccons _ _ Rx (cereg_ren xi _ (cereg_shift dvar _ Gr)))) as R2.
  exists (PB' xi dvar (comp_shift t x)), (EB' xi dvar (comp_shift t x)).
  assert (D2 : glu l B (cenv_shift t (ccons x (cenv_ren xi (cenv_shift dvar rho)))) (dcomp t (dcomp dvar delta))
      (PB' xi dvar (comp_shift t x)) (EB' xi dvar (comp_shift t x))).
  { refine (glu_ext _ _ _ _ _ _ _ _ R1 R2 _ (seq_stage_dvar t delta) (HB' xi dvar _ Hx')).
    refine (ceenv_trans _ _ _ (ceenv_ccons _ _ _ _ (comp_eq_refl _) (ceenv_stage_dvar xi t rho Gr))
      (ceenv_sym _ _ (ceenv_shift_ccons _ _ _))). }
  split; [exact D2 |].
  rewrite ty_dsubst_subst1, ty_dsubst_ren; cbn [tm_dsubst]; rewrite tm_dsubst_ren.
  exact (glu_tm_comp _ _ _ _ _ _ _ _ _ _ _ D2 R2
    (creg_shift _ _ (creg_app _ _ (creg_ren _ _ Gc) Rx))
    (comp_eq_sym _ _ (comp_eq_shift_app _ _ _ Rx)) HE').
Qed.

(** A term glued at a Σ type: its first projection is glued at the first part. *)
Lemma gl_fst l A B rho delta PA EA PB EB Gamma T S1 S2 u c : cereg rho -> creg c ->
  (forall xi s, glu l A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PA xi s) (EA xi s)) ->
  (forall xi s x, cper A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) x x ->
     glu l B (ccons x (cenv_ren xi (cenv_shift s rho))) (dcomp s delta) (PB xi s x) (EB xi s x)) ->
  gfam A rho delta PA EA PB Gamma S1 S2 ->
  gl l (TSigma A B) rho delta Gamma T u c ->
  gl l A (cenv_ren (fun n => n) (cenv_shift dvar rho)) (dcomp dvar delta) Gamma S1 (fst u) (cfst c).
Proof.
  intros Gr Gc HA HB Hg H t.
  destruct (H t) as (P' & E' & D' & He).
  destruct (glu_sigma_inv _ _ _ _ _ _ _ _ D') as (PA' & EA' & PB' & EB' & HA' & HB' & _ & HE).
  apply HE in He; destruct He as (Hb & T1 & T2 & _ & Hf & _ & H1 & _).
  pose proof (gfam_dsubst l A B rho delta t PA EA PB EB PA' EA' PB' EB' Gr HA HB HA' HB' Gamma S1 S2 Hg) as Hg'.
  pose proof (has_ty_wf_ctx _ _ _ _ (proj1 (proj2 Hb))) as Wd.
  assert (Hxi0 : ren_ok (fun n => n) (dctx dvar (dctx t Gamma)) (dctx t Gamma))
    by (rewrite dctx_id; apply ren_ok_id).
  pose proof (gfam_dom_eq l A _ _ PA' EA' PB' _ T1 T2 _ _ (cereg_shift t _ Gr) HA' Hf Hg' dvar _ _ Hxi0 Wd) as EQ.
  rewrite !ty_ren_id, !ty_dsubst_id in EQ.
  pose proof (cereg_ren (fun n => n) _ (cereg_shift dvar _ (cereg_shift t _ Gr))) as R1.
  pose proof (cereg_shift t _ (cereg_ren (fun n => n) _ (cereg_shift dvar _ Gr))) as R2.
  exists (PA' (fun n => n) dvar), (EA' (fun n => n) dvar).
  assert (D2 : glu l A (cenv_shift t (cenv_ren (fun n => n) (cenv_shift dvar rho))) (dcomp t (dcomp dvar delta))
      (PA' (fun n => n) dvar) (EA' (fun n => n) dvar))
    by exact (glu_ext _ _ _ _ _ _ _ _ R1 R2 (ceenv_stage_dvar _ t rho Gr) (seq_stage_dvar t delta) (HA' _ dvar)).
  split; [exact D2 |].
  pose proof (glu_tm_ty _ _ _ _ _ _ _ _ _ _ _ (HA' (fun n => n) dvar) R1 H1 EQ) as H2.
  exact (glu_tm_comp _ _ _ _ _ _ _ _ _ _ _ D2 R2
    (creg_shift _ _ (creg_fst _ Gc)) (comp_eq_sym _ _ (comp_eq_shift_fst _ _)) H2).
Qed.

(** Its second projection is glued at the second part at the first
    projection. *)
Lemma gl_snd l A B rho delta PA EA PB EB Gamma T S1 S2 u c : cereg rho -> creg c ->
  (forall xi s, glu l A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) (PA xi s) (EA xi s)) ->
  (forall xi s x, cper A (cenv_ren xi (cenv_shift s rho)) (dcomp s delta) x x ->
     glu l B (ccons x (cenv_ren xi (cenv_shift s rho))) (dcomp s delta) (PB xi s x) (EB xi s x)) ->
  gfam A rho delta PA EA PB Gamma S1 S2 ->
  gl l (TSigma A B) rho delta Gamma T u c ->
  gtie Gamma S1 (fst u) (cfst c) ->
  gl l B (ccons (cfst c) (cenv_ren (fun n => n) (cenv_shift dvar rho))) (dcomp dvar delta) Gamma
    (ty_subst1 (fst u) S2) (snd u) (csnd c).
Proof.
  intros Gr Gc HA HB Hg H Hty t.
  pose proof (gl_fst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gc HA HB Hg H) as Fst.
  destruct (H t) as (P' & E' & D' & He).
  destruct (glu_sigma_inv _ _ _ _ _ _ _ _ D') as (PA' & EA' & PB' & EB' & HA' & HB' & _ & HE).
  apply HE in He; destruct He as (Hb & T1 & T2 & _ & Hf & Hx & _ & H2).
  pose proof (gfam_dsubst l A B rho delta t PA EA PB EB PA' EA' PB' EB' Gr HA HB HA' HB' Gamma S1 S2 Hg) as Hg'.
  pose proof (cereg_shift t _ Gr) as Gt.
  pose proof (has_ty_wf_ctx _ _ _ _ (proj1 (proj2 Hb))) as Wd.
  assert (Hxi0 : ren_ok (fun n => n) (dctx dvar (dctx t Gamma)) (dctx t Gamma))
    by (rewrite dctx_id; apply ren_ok_id).
  pose proof (gsigma_guard _ _ _ _ Gt (proj1 Hb) Hx) as Hx0.
  assert (Rx : creg (cfst (comp_shift t c))) by exact (creg_fst _ (creg_shift _ _ Gc)).
  assert (R0 : cereg (cenv_ren (fun n => n) (cenv_shift dvar (cenv_shift t rho))))
    by exact (cereg_ren _ _ (cereg_shift dvar _ Gt)).
  (* the first projection at the restaged first part *)
  assert (Hb0 : gout EA' (fun n => n) dvar (dctx t Gamma)
      (ty_ren (fun n => n) (ty_dsubst dvar (ty_dsubst t S1))) (fst (tm_dsubst t u)) (cfst (comp_shift t c))).
  { apply (gout_of_gl _ _ _ _ _ _ _ _ _ _ _ _ Gt HA').
    rewrite ty_ren_id, ty_dsubst_id; change (fst (tm_dsubst t u)) with (tm_dsubst t (fst u)).
    pose proof (gl_dsubst _ t _ _ _ _ _ _ _ (cereg_ren _ _ (cereg_shift dvar _ Gr)) (creg_fst _ Gc) Fst) as Ft.
    refine (gl_ext _ _ _ _ _ _ _ _ _ _ _ (cereg_shift t _ (cereg_ren _ _ (cereg_shift dvar _ Gr))) R0
      (ceenv_sym _ _ (ceenv_stage_dvar _ t rho Gr)) (seq_sym _ _ (seq_stage_dvar t delta)) Rx (comp_eq_shift_fst _ _) Ft). }
  (* its relation to the term *)
  assert (Ht0 : gtie (dctx t Gamma) (ty_ren (fun n => n) (ty_dsubst dvar (ty_dsubst t S1))) (fst (tm_dsubst t u)) (cfst (comp_shift t c))).
  { rewrite ty_ren_id, ty_dsubst_id.
    exact (gtie_ext _ _ _ _ _ Rx (comp_eq_shift_fst _ _) (gtie_dsubst t _ _ _ _ (creg_fst _ Gc) Hty)). }
  pose proof (gfam_cod_eq l A B _ _ PA' EA' PB' EB' _ T1 T2 _ _ Gt HA' HB' Hf Hg' dvar _ _ _ _ Hxi0 Wd Hx0 Hb0 Ht0) as EQ.
  rewrite !ty_ren_up_id, !ty_dsubst_id in EQ.
  (* the clause, read at the identity *)
  pose proof (gout_dom_conv l A _ _ PA' EA' PB' _ T1 T2 _ _ Gt HA' Hf Hg' dvar _ _ _ _ Hxi0 Wd Hb0) as Hb1.
  pose proof (gtie_ty _ _ _ _ _ (TE_sym _ _ _ _ (gfam_dom_eq l A _ _ PA' EA' PB' _ T1 T2 _ _ Gt HA' Hf Hg' dvar _ _ Hxi0 Wd)) Ht0) as Ht1.
  rewrite ty_dsubst_id in Hb1, Ht1.
  rewrite <- (tm_ren_id (tm_dsubst t u)) in Hb1, Ht1.
  pose proof (H2 _ _ (ren_ok_id _) Wd _ Hx0 (comp_eq_sym _ _ (comp_eq_ren_id _)) Hb1 Ht1) as H2'.
  rewrite tm_ren_id, ty_ren_up_id in H2'.
  pose proof (cereg_ccons _ _ Rx R0) as R1.
  pose proof (cereg_shift t _ (cereg_ccons _ _ (creg_fst _ Gc) (cereg_ren (fun n => n) _ (cereg_shift dvar _ Gr)))) as R2.
  exists (PB' (fun n => n) dvar (cfst (comp_shift t c))), (EB' (fun n => n) dvar (cfst (comp_shift t c))).
  assert (D2 : glu l B (cenv_shift t (ccons (cfst c) (cenv_ren (fun n => n) (cenv_shift dvar rho))))
      (dcomp t (dcomp dvar delta)) (PB' (fun n => n) dvar (cfst (comp_shift t c)))
      (EB' (fun n => n) dvar (cfst (comp_shift t c)))).
  { refine (glu_ext _ _ _ _ _ _ _ _ R1 R2 _ (seq_stage_dvar t delta) (HB' _ dvar _ Hx0)).
    refine (ceenv_trans _ _ _ (ceenv_ccons _ _ _ _ (comp_eq_sym _ _ (comp_eq_shift_fst _ _)) (ceenv_stage_dvar _ t rho Gr))
      (ceenv_sym _ _ (ceenv_shift_ccons _ _ _))). }
  split; [exact D2 |].
  rewrite ty_dsubst_subst1; cbn [tm_dsubst].
  pose proof (glu_tm_ty _ _ _ _ _ _ _ _ _ _ _ (HB' _ dvar _ Hx0) R1 H2' EQ) as H3.
  exact (glu_tm_comp _ _ _ _ _ _ _ _ _ _ _ D2 R2
    (creg_shift _ _ (creg_snd _ Gc))
    (comp_eq_trans _ _ _ (comp_eq_ren_id _) (comp_eq_sym _ _ (comp_eq_shift_snd _ _ Gc))) H3).
Qed.

(** A term glued at a path type: its application at any dimension, at any
    stage, is glued at the line there. *)
Lemma gl_papp l A a0 a1 rho delta PA EA Gamma T S1 s0 s1 u c sigma r : cereg rho -> creg c ->
  (forall s r, glu l A (cenv_shift s rho) (dscons r (dcomp s delta)) (PA s r) (EA s r)) ->
  gpath_parts a0 a1 rho delta PA EA Gamma S1 s0 s1 ->
  gl l (TPath A a0 a1) rho delta Gamma T u c ->
  gl l A (cenv_shift sigma rho) (dscons r (dcomp sigma delta)) (dctx sigma Gamma)
    (ty_dsubst (dscons r sigma) S1) (papp (tm_dsubst sigma u) r) (cpapp (comp_shift sigma c) r).
Proof.
  intros Gr Gc HA (Hs & _ & _) H t.
  set (w := dcomp t sigma); set (r' := dsubst t r).
  destruct (H w) as (P' & E' & D' & He).
  destruct (glu_path_inv _ _ _ _ _ _ _ _ _ D') as (PA' & EA' & HA' & _ & HE).
  apply HE in He; destruct He as (Hb & T1 & t0 & t1 & _ & (HL & _ & _) & Hr).
  pose proof (cereg_shift w _ Gr) as Gw.
  pose proof (HL dvar r') as Po; rewrite dctx_id in Po.
  pose proof (Hs w r') as Ps.
  pose proof (cereg_shift dvar _ Gw) as G0.
  assert (Sd : seq (dcomp dvar (dcomp w delta)) (dcomp w delta)) by exact (dcomp_id_l _).
  assert (EQ : ty_eq [] (dctx w Gamma) (ty_dsubst (dscons r' dvar) T1) (ty_dsubst (dscons r' w) S1)).
  { refine (TE_sym _ _ _ _ (tyof_unique _ _ _ _ _ _ _ _ Gw (ceenv_shift_dvar _ Gw) _
      (glu_tyof _ _ _ _ _ _ _ (HA w r') Gw _ _ Ps)
      (glu_tyof _ _ _ _ _ _ _ (HA' dvar r') G0 _ _ Po))).
    intros [| n]; [reflexivity | exact (Sd n)]. }
  pose proof (Hr r') as H1.
  pose proof (glu_tm_ty _ _ _ _ _ _ _ _ _ _ _ (HA' dvar r') G0 H1 EQ) as H2.
  pose proof (cereg_shift t _ (cereg_shift sigma _ Gr)) as R2.
  assert (D2 : glu l A (cenv_shift t (cenv_shift sigma rho)) (dcomp t (dscons r (dcomp sigma delta)))
      (PA' dvar r') (EA' dvar r')).
  { refine (glu_ext _ _ _ _ _ _ _ _ G0 R2 _ _ (HA' dvar r')).
    - exact (ceenv_trans _ _ _ (ceenv_shift_dvar _ Gw) (ceenv_sym _ _ (ceenv_shift_comp _ _ _ Gr))).
    - intros [| n]; [reflexivity |].
      exact (seq_trans _ _ _ Sd (dcomp_assoc _ _ _) n). }
  exists (PA' dvar r'), (EA' dvar r'); split; [exact D2 |].
  assert (Ety : ty_dsubst t (ty_dsubst (dscons r sigma) S1) = ty_dsubst (dscons r' w) S1).
  { rewrite ty_dsubst_comp; apply ty_dsubst_ext; intros [| n]; reflexivity. }
  rewrite dctx_comp, Ety; cbn [tm_dsubst]; rewrite tm_dsubst_comp.
  refine (glu_tm_comp _ _ _ _ _ _ _ _ _ _ _ D2 R2
    (creg_shift _ _ (creg_papp _ _ (creg_shift _ _ Gc))) _ H2).
  exact (comp_eq_sym _ _ (comp_eq_trans _ _ _ (comp_eq_shift_papp _ _ _)
    (comp_eq_papp _ _ _ (comp_eq_shift_comp _ _ _ Gc)))).
Qed.

(** * Examples *)

(** A term glued at a path type is glued at the line at a dimension, at the
    identity stage. *)
Example gl_papp_id l A a0 a1 rho delta PA EA Gamma T S1 s0 s1 u c r : cereg rho -> creg c ->
  (forall s r, glu l A (cenv_shift s rho) (dscons r (dcomp s delta)) (PA s r) (EA s r)) ->
  gpath_parts a0 a1 rho delta PA EA Gamma S1 s0 s1 ->
  gl l (TPath A a0 a1) rho delta Gamma T u c ->
  gl l A (cenv_shift dvar rho) (dscons r (dcomp dvar delta)) (dctx dvar Gamma)
    (ty_dsubst (dscons r dvar) S1) (papp (tm_dsubst dvar u) r) (cpapp (comp_shift dvar c) r).
Proof. intros Gr Gc HA Hp H; exact (gl_papp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gc HA Hp H). Qed.
