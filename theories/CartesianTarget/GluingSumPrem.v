(** The premises of a composition at a part of a sum in C5's gluing
    family. Off its cofibration, where the base of a composition at
    [TSum A B] and its tube at every stage on the cofibration read
    injections into the part [bp] (GluingSumPart.v), the composition at
    the part [part_ty δ (spart bp A B)] under the payloads of the base and
    of the tube ([part_env], as [vcom_sum] composes there), of the
    projection [tproj] of the tube by [sumrec] and of the base's payload,
    has the premises of the Kan predicate ([gsum_part_prem]): the line's
    part is related to the part at the composition's own stage
    ([gsp_rel]), the composition is well typed and the composition at the
    sum is its injection ([gsp_kan], by GluingComSumEq.v's
    [com_sum_inj]), the projection of the tube on the cofibration is the
    tube's payload ([gsp_tube_proj]), and the model's premises are
    NbeSumPrem.v's [ckan_prem_sum_part]. A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's GluingKanSigmaFst.v
    ([gsig_fst_prem], the premises of the composition of first
    components) and NbeSumPrem.v (the premises at the part in the
    completeness model).

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export GluingSumPart.
From Loquat.CartesianTarget Require Import NbeRbSum NbeSumPrem GluingComSumEq Presupposition NbeSemComplete
  GluingReifyS1.
Import ListNotations.

(** * The premises at the part *)

Section Prem.
Variables (l : nat) (A B : ty) (rho : cenv) (delta : stage) (Delta : list ty) (A' : ty)
  (r r' : dim) (a : cof) (t b T Bm : tm).
Hypotheses (G : cereg rho) (H : gcom_prem l (TSum A B) rho delta Delta A' r r' a t b T Bm).

Local Notation Eg := (cenv_shift dshift rho).
Local Notation Dg := (dscons (dvar 0) (dcomp dshift delta)).

Variables (bp : bool) (L1 L2 : ty) (PA PB : (nat -> nat) -> stage -> gtype) (EA EB : (nat -> nat) -> stage -> gterm).
Hypotheses (DA : forall xi s, glu l A (cenv_ren xi (cenv_shift s Eg)) (dcomp s Dg) (PA xi s) (EA xi s))
  (DB : forall xi s, glu l B (cenv_ren xi (cenv_shift s Eg)) (dcomp s Dg) (PB xi s) (EB xi s))
  (QL : ty_eq [] (dshift_ctx Delta) A' (TSum L1 L2))
  (Hs : gsum_parts A B Eg Dg PA PB (dshift_ctx Delta) L1 L2)
  (Hw : cpart bp (ceval Bm rho delta))
  (Hf : forall s x, Semantics.sat (dcomp s delta) a -> cpart bp (ctube T rho delta s x)).

Local Notation Y := (spart bp A B).
Local Notation X := (spart bp L1 L2).
Local Notation Es s := (cenv_shift s rho).
Local Notation Ep := (part_env Bm T rho delta).
Local Notation Xp := (part_ty delta Y).
Local Notation q := (dsubst delta r).

Let GS s : cereg (Es s) := cereg_shift s _ G.
Let GE : cereg Ep := cereg_part_env Bm T rho delta G.
Let gsp_line := gsp_line l A B rho delta Delta A' r r' a t b T Bm G H bp L1 L2 PA PB EA EB DA DB Hs.
Let gsp_to_part := gsp_to_part l A B rho delta Delta A' r r' a t b T Bm G H bp.
Let gsp_tube := gsp_tube l A B rho delta Delta A' r r' a t b T Bm G H bp L1 L2 PA PB EA EB DA DB QL Hs Hf.
Let gsp_base := gsp_base l A B rho delta Delta A' r r' a t b T Bm G H bp L1 L2 PA PB EA EB DA DB QL Hs Hw.

Lemma sinj_tinj (v : tm) : sinj bp v = tinj bp v.
Proof. destruct bp; reflexivity. Qed.

Lemma gsp_wfp : wf_ty [] (dshift_ctx Delta) L1 /\ wf_ty [] (dshift_ctx Delta) L2.
Proof. exact (wf_sum_inv _ _ _ _ (proj2 (ty_eq_wf_ty _ _ _ _ QL))). Qed.

Lemma gsp_wfx : wf_ty [] (dshift_ctx Delta) X.
Proof. destruct gsp_wfp as (W1 & W2); destruct bp; assumption. Qed.

(** The filler of the base's coercion along the part, the other branch of
    the tube's projection. *)
Lemma gsp_fill b0 : has_ty [] Delta b0 (ty_dsubst1 q X) ->
  has_ty [] (dshift_ctx Delta) (fill X q cbot abort b0) X.
Proof.
  intros Hb0; pose proof (has_ty_fill _ _ _ _ _ _ _ _ (kan_ok_coe [] Delta X q q b0 gsp_wfx Hb0)) as Hd.
  cbn [cshift_ctx map] in Hd; exact Hd.
Qed.

(** The projection of the tube, on the cofibration, is the tube's payload,
    glued at the part to the tube of the composition at the part. *)
Lemma gsp_tube_proj s x b0 : has_ty [] Delta b0 (ty_dsubst1 q X) -> Semantics.sat (dcomp s delta) a ->
  let t' := tproj bp X (fill X q cbot abort b0) t in
  gl_one l Xp (cenv_shift s Ep) (dscons x (dcomp s dvar)) (dctx s Delta) (ty_dsubst (dscons x s) X)
    (tm_dsubst (dscons x s) t') (ctube (papp (var 1) (dvar 0)) Ep dvar s x) /\
  gtie (dctx s Delta) (ty_dsubst (dscons x s) X) (tm_dsubst (dscons x s) t') (ctube (papp (var 1) (dvar 0)) Ep dvar s x).
Proof.
  intros Hb0 Ha t'.
  assert (GSE : cereg (cenv_shift s Ep)) by apply cereg_shift, GE.
  destruct (gsp_tube s x Ha) as (v & Ev & Hg & Hy).
  pose proof (gl_typed _ _ _ _ _ _ _ _ Hg) as Hv.
  destruct gsp_wfp as (W1 & W2).
  pose proof (wf_ty_dsubst (dscons x s) _ _ W1) as W1s; pose proof (wf_ty_dsubst (dscons x s) _ _ W2) as W2s.
  pose proof (has_ty_dsubst (dscons x s) _ _ _ (gsp_fill b0 Hb0)) as Ds.
  rewrite dctx_dscons_dshift in W1s, W2s, Ds.
  cbn [ty_dsubst] in Ev; rewrite sinj_tinj in Ev.
  rewrite spart_dsubst in Hv, Ds |- *.
  assert (Et : tm_eq [] (dctx s Delta) v (tm_dsubst (dscons x s) t') (spart bp (ty_dsubst (dscons x s) L1) (ty_dsubst (dscons x s) L2))).
  { unfold t'; rewrite tproj_dsubst, spart_dsubst; apply E_sym.
    exact (E_trans _ _ _ _ _ _ (tproj_cong _ _ _ _ bp _ W1s W2s _ _ Ds Ev) (tproj_inj _ _ _ _ bp _ W1s W2s _ Ds Hv)). }
  rewrite spart_dsubst in Hg, Hy.
  split.
  - apply (gl_one_of_gl _ _ _ _ _ _ _ _ GSE (creg_eval _ _ _ GSE)).
    exact (gl_conv _ _ _ _ _ _ _ _ _ _ GSE Hg (TE_refl _ _ _ (has_ty_wf_ty _ _ _ _ Hv)) Et).
  - exact (gtie_conv _ _ _ _ _ _ (TE_refl _ _ _ (has_ty_wf_ty _ _ _ _ Hv)) Et Hy).
Qed.

(** The part of the line is related to the part at the composition's own
    stage. *)
Lemma gsp_rel : gty_rel (dshift_ctx Delta) X Xp (cenv_shift dshift Ep) (dup dvar).
Proof.
  pose proof Hs as (RA & RB & _).
  assert (Hr : gty_rel (dshift_ctx Delta) X Y Eg Dg) by (destruct bp; assumption).
  intros tau xi Delta' Hxi HD.
  destruct (Hr tau xi Delta' Hxi HD) as (k & C).
  exists k.
  pose proof (cereg_cenv_ctx Delta' (fun k => k)) as Gz.
  assert (GR : cereg (cenv_ren xi (cenv_shift tau (cenv_shift dshift Ep)))) by (apply cereg_ren, cereg_shift, cereg_shift, GE).
  assert (GEt : cereg (cenv_ren xi (cenv_shift tau Eg))) by (apply cereg_ren, cereg_shift, cereg_shift, G).
  apply (cteq_part_r _ _ _ _ _ _ (cenv_ren xi (cenv_shift tau Eg)) _ _ Gz GR GEt (ceenv_refl _)).
  refine (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gz GEt Gz GEt (ceenv_refl _) (seq_refl _) (ceenv_refl _) _ C).
  intros [| i]; [reflexivity |]; unfold dcomp, dup; cbn [dscons].
  destruct (delta i); reflexivity.
Qed.

(** Off the cofibration, the composition at the part is well typed, and the
    composition at the sum of the line's parts is its injection. *)
Lemma gsp_kan b0 : decide [] (csubst delta a) = false -> has_ty [] Delta b0 (ty_dsubst1 q X) ->
  tm_eq [] Delta b (sinj bp b0) (ty_dsubst1 q (TSum L1 L2)) ->
  let t' := tproj bp X (fill X q cbot abort b0) t in
  kan_ok [] Delta X q (dsubst delta r') (csubst delta a) t' b0 /\
  tm_eq [] Delta (com (TSum L1 L2) q (dsubst delta r') (csubst delta a) t b)
    (sinj bp (com X q (dsubst delta r') (csubst delta a) t' b0)) (ty_dsubst1 (dsubst delta r') (TSum L1 L2)).
Proof.
  intros Ea Hb0 Eb t'.
  pose proof (kan_ok_conv _ _ _ _ _ _ _ _ (gp_kan _ _ _ _ _ _ _ _ _ _ _ _ _ H) QL) as HK.
  set (Cs := nf (cshift (ccanon (csubst delta a)))).
  assert (Hent : entails [cshift (csubst delta a)] (dnf Cs)).
  { apply (proj1 (nf_equiv _ _)); exact (entails_shift [csubst delta a] _ (proj1 (ccanon_entails _ Ea))). }
  assert (Hc : forall C, In C Cs -> clause_ok C = true -> exists v,
    has_ty [] (dctx (face_mgu C) (dshift_ctx Delta)) v (ty_dsubst (face_mgu C) (tside bp L1 L2)) /\
    tm_eq [] (dctx (face_mgu C) (dshift_ctx Delta)) (tm_dsubst (face_mgu C) t) (tinj bp v)
      (ty_dsubst (face_mgu C) (TSum L1 L2))).
  { intros C HC Hok.
    set (th := face_mgu C); set (s := dcomp (fun n => th (S n)) dvar).
    pose proof (decide_face_shift _ C HC Hok) as Dk; fold th in Dk.
    assert (E0 : csubst (dcomp dvar delta) a = csubst delta a) by (apply csubst_ext, dcomp_id_l).
    assert (Sk : Semantics.sat (dcomp s delta) a) by (apply (tube_sat th dvar delta a); rewrite E0; exact Dk).
    destruct (gsp_tube s (th 0) Sk) as (v & Ev & Hg & _).
    assert (Ectx : dctx th (dshift_ctx Delta) = dctx s Delta)
      by (pose proof (tube_ctx th dvar Delta) as E; rewrite dctx_id in E; exact E).
    exists v; rewrite Ectx.
    replace (tm_dsubst th t) with (tm_dsubst (dscons (th 0) s) t) by (apply tm_dsubst_ext; intros [| i]; reflexivity).
    replace (ty_dsubst th (TSum L1 L2)) with (ty_dsubst (dscons (th 0) s) (TSum L1 L2))
      by (apply ty_dsubst_ext; intros [| i]; reflexivity).
    replace (ty_dsubst th (tside bp L1 L2)) with (ty_dsubst (dscons (th 0) s) (spart bp L1 L2))
      by (apply ty_dsubst_ext; intros [| i]; reflexivity).
    split; [exact (gl_typed _ _ _ _ _ _ _ _ Hg) | rewrite <- sinj_tinj; exact Ev]. }
  rewrite sinj_tinj in Eb.
  destruct (com_sum_inj Delta L1 L2 bp q (dsubst delta r') (csubst delta a) t b b0 Cs HK Hent Hc Hb0 Eb) as (K & E).
  split; [exact K | rewrite sinj_tinj; exact E].
Qed.

(** * The premises at the part *)

(** Off the cofibration, where the base and the tube on the cofibration
    read injections into the part [bp], the composition at the part, of
    the projection of the tube and of the base's payload, under the
    payloads of the base and of the tube, has the premises of the Kan
    predicate. *)
Theorem gsum_part_prem : decide [] (csubst delta a) = false -> exists b0,
  tm_eq [] Delta b (sinj bp b0) (ty_dsubst1 q (TSum L1 L2)) /\
  gcom_prem l Xp Ep dvar Delta X q (dsubst delta r') (csubst delta a)
    (tproj bp X (fill X q cbot abort b0) t) b0 (papp (var 1) (dvar 0)) (var 0).
Proof.
  intros Ea.
  destruct gsp_base as (b0 & Eb & Gb & Yb).
  pose proof (gl_typed _ _ _ _ _ _ _ _ Gb) as Hb0.
  destruct (gsp_kan b0 Ea Hb0 Eb) as (K & _).
  exists b0; split; [exact Eb |].
  pose proof (ckan_prem_sum_part l bp A B A B rho rho delta r r r' r' a a T T Bm Bm G G
    (gp_model _ _ _ _ _ _ _ _ _ _ _ _ _ H) Hw Hf) as M.
  apply gcom_prem_of.
  - exact gsp_rel.
  - intros s x; exact (gty_one_model _ _ _ _ _ _ _ _ _ (GS s) (cereg_shift _ _ GE) (gsp_to_part s x) (gsp_line s x)).
  - rewrite !dsubst_id, csubst_id; exact K.
  - intros s x Hs'; apply (proj1 (sp_sat delta s a)) in Hs'; exact (proj1 (gsp_tube_proj s x b0 Hb0 Hs')).
  - intros s x Hs'; apply (proj1 (sp_sat delta s a)) in Hs'; exact (proj2 (gsp_tube_proj s x b0 Hb0 Hs')).
  - rewrite dsubst_id; exact Gb.
  - rewrite dsubst_id; exact Yb.
  - exact M.
Qed.

End Prem.
