(** C3's glued Glue lines at one environment, toward the Kan property
    of the gluing relation at Glue lines (GluingComAtLine.v's
    [glued_com_at] at [TGlue]). A glued Glue type is glued, and equal,
    to the Glue type on its code's cofibration under the stage
    ([glued_ty_glue_cof]), the form GluingIcomAt.v's
    [glued_icom_glue_eval] asks. Where [∀z.α] holds at a stage of the
    composition's context, the composition restaged there is a
    composition at the line [T]: its line glued to [T], its typing, its
    tube and its base ([glued_glue_part_at]); so there, where the Kan
    property holds at [T], the composition at the Glue line is glued to
    the value of the composition at [T] ([rglued_com_glue_part_at]),
    Evaluation.v's reading of [com] at a Glue line where [∀z.α] holds.
    Part (l4c3a) of docs/plans/c3-plainness.md.

    Source: Written here, following C3's GluingComGlueRule.v, whose
    [glued_com_rule_glue_of] reads the composition at [T] where [∀z.α]
    holds in the glued judgments by [TE_glue_face], here at the level of
    values at one stage, for the Kan operation of Glue types of Angiuli,
    Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax and
    models of Cartesian cubical type theory, Mathematical Structures in
    Computer Science 31, 2021, published version, §2.11 (pp. 448–449).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingIcomAt,
    CartesianCircle.GlueTyping, CartesianCircle.ComGlueTyping,
    CartesianCircle.OpenKanGlue, CartesianCircle.GluingComGlueRule,
    CartesianInterval.Decision, CartesianInterval.StageDecisions,
    CartesianInterval.Stability, CartesianInterval.FacesCanon,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision StageDecisions Stability FacesCanon.
From Loquat.CartesianCircle Require Export GluingIcomAt.
From Loquat.CartesianCircle Require Import GlueTyping ComGlueTyping OpenKanGlue GluingComGlueRule.
Import ListNotations.

(** * The code's cofibration *)

(** A glued Glue type is glued, and equal, to the Glue type on its
    code's cofibration under the stage. *)
Lemma glued_ty_glue_cof c0 s1 s2 Delta c T1 f B a A1 g B' rho delta :
  glued_ty (SGlue c0 s1 s2) Delta (TGlue c T1 f B) (TGlue a A1 g B') rho delta ->
  glued_ty (SGlue c0 s1 s2) Delta (TGlue (csubst delta a) T1 f B) (TGlue a A1 g B') rho delta /\
  ty_eq [] Delta (TGlue (csubst delta a) T1 f B) (TGlue c T1 f B).
Proof.
  intros [Rr H]; split.
  - split; [exact Rr |]; intros sigma.
    destruct (H sigma) as (Hw & Hc & Hc' & HB & Hp); cbn [ty_dsubst] in Hw |- *.
    rewrite csubst_comp; fold (dcomp sigma delta).
    destruct (glue_cof_conv _ _ _ _ _ _ _ Hw Hc Hc') as [Hw' _].
    split; [exact Hw' |]; split; [apply E_hyp, in_eq |]; split; [apply E_hyp, in_eq |].
    split; [exact HB |]; rewrite (decide_agree _ _ Hc' Hc); exact Hp.
  - destruct (H dvar) as (Hw & Hc & Hc' & _); cbn [ty_dsubst] in Hw.
    rewrite dctx_id, csubst_id, ty_dsubst_id, tm_dsubst_id, ty_dsubst_id in Hw.
    rewrite (csubst_ext (dcomp dvar delta) delta) in Hc, Hc' by (intros i; apply dsubst_id).
    rewrite csubst_id in Hc, Hc'.
    exact (proj2 (glue_cof_conv _ _ _ _ _ _ _ Hw Hc Hc')).
Qed.

(** * Where [∀z.α] holds *)

(** At a stage where [∀z.α] holds, the Glue line's cofibration holds at
    every stage of the restaged line's context. *)
Lemma entails_glue_part_at a delta sigma theta :
  decide [] (csubst (dcomp sigma delta) (call a)) = true ->
  entails [] (csubst theta (csubst (dup sigma) (csubst (dup delta) a))).
Proof.
  intros H; apply decide_sound.
  pose proof (decide_call_at a (dcomp sigma delta) (dcomp theta dshift) (theta 0) H) as H'.
  rewrite !csubst_comp; erewrite csubst_ext; [exact H' |].
  intros [| i]; unfold dcomp; deq.
Qed.

(** The composition at a Glue line restaged at a stage where [∀z.α]
    holds, a composition at [T]: its line glued to [T], its typing,
    its tube and its base. *)
Lemma glued_glue_part_at c0 s1 s2 Delta T' f' B' a T f B rho delta r r' c t b Tt Bb sigma :
  shape_skel s1 = shape_skel (shape_of T') -> shape_skel s2 = shape_skel (shape_of B') ->
  erel rho rho ->
  glued_ty (SGlue c0 s1 s2) (dshift_ctx Delta) (TGlue (csubst (dup delta) a) T' f' B') (TGlue a T f B)
    (venv dshift rho) (dup delta) ->
  kan_ok [] Delta (TGlue (csubst (dup delta) a) T' f' B') (dsubst delta r) (dsubst delta r')
    (csubst delta c) t b ->
  (forall m tau, entails [] (csubst tau (cshift (csubst delta c))) ->
     rglued (SGlue c0 s1 s2) (dctx tau (dshift_ctx Delta))
       (ty_dsubst tau (TGlue (csubst (dup delta) a) T' f' B'))
       (tm_dsubst tau t) (eval m Tt (venv dshift rho) (dup delta) tau)) ->
  (forall m, glued (SGlue c0 s1 s2) Delta
     (ty_dsubst1 (dsubst delta r) (TGlue (csubst (dup delta) a) T' f' B')) b (eval m Bb rho delta)) ->
  decide [] (csubst (dcomp sigma delta) (call a)) = true ->
  glued_ty s1 (dshift_ctx (dctx sigma Delta)) (ty_dsubst (dup sigma) T') T
    (venv dshift (venv sigma rho)) (dup (dcomp sigma delta)) /\
  kan_ok [] (dctx sigma Delta) (ty_dsubst (dup sigma) T') (dsubst (dcomp sigma delta) r)
    (dsubst (dcomp sigma delta) r') (csubst (dcomp sigma delta) c) (tm_dsubst (dup sigma) t)
    (tm_dsubst sigma b) /\
  (forall m theta, entails [] (csubst theta (cshift (csubst (dcomp sigma delta) c))) ->
     rglued s1 (dctx theta (dshift_ctx (dctx sigma Delta))) (ty_dsubst theta (ty_dsubst (dup sigma) T'))
       (tm_dsubst theta (tm_dsubst (dup sigma) t))
       (eval m Tt (venv dshift (venv sigma rho)) (dup (dcomp sigma delta)) theta)) /\
  (forall m, glued s1 (dctx sigma Delta)
     (ty_dsubst1 (dsubst (dcomp sigma delta) r) (ty_dsubst (dup sigma) T')) (tm_dsubst sigma b)
     (eval m Bb (venv sigma rho) (dcomp sigma delta))).
Proof.
  intros Hs1 Hs2 Rr GL HK Ht Hb Ha.
  pose proof (entails_glue_part_at _ _ _ dvar Ha) as Ha0; rewrite csubst_id in Ha0.
  split; [| split; [| split]].
  - (* the line *)
    pose proof (glued_ty_dsubst (dup sigma) _ _ _ _ _ _ GL) as GL2.
    cbn [ty_dsubst] in GL2.
    pose proof (glued_ty_part _ _ _ _ _ _ _ _ _ _ _ _ _ _ GL2 (decide_complete _ _ Ha0)) as GT.
    replace (dctx (dup sigma) (dshift_ctx Delta)) with (dshift_ctx (dctx sigma Delta)) in GT
      by (rewrite <- (dctx_dshift Delta), <- (dctx_dshift (dctx sigma Delta)), !dctx_comp;
          apply dctx_ext; intros i; deq).
    refine (glued_ty_ext _ _ _ _ _ _ _ _ GT _ _ _).
    + apply erel_venv; [apply erel_venv; [exact Rr | apply seq_refl] | apply seq_refl].
    + apply env_req_of_erel, erel_venv2; [exact Rr | intros i; deq].
    + intros [| i]; unfold dcomp; deq.
  - (* the typing *)
    pose proof (kan_ok_dsubst sigma _ _ _ _ _ _ _ _ (kan_ok_glue_line _ _ _ _ _ _ _ _ _ _ _ HK)) as K.
    cbn [map] in K; rewrite !dsubst_comp, csubst_comp in K; fold (dcomp sigma delta) in K.
    replace (csubst sigma (call (csubst (dup delta) a))) with (csubst (dcomp sigma delta) (call a)) in K
      by (unfold dcomp; rewrite <- csubst_comp; reflexivity).
    exact (kan_ok_cut _ _ _ _ _ _ _ _ (decide_sound _ _ Ha) K).
  - (* the tube, at [T] by its face rule *)
    intros m theta Hc.
    pose proof (tube_restage _ _ _ _ _ _ _ _ Rr Ht m sigma theta Hc) as G.
    pose proof (rglued_typed _ _ _ _ _ G) as Hty; cbn [ty_dsubst] in G, Hty.
    refine (rglued_conv _ _ _ _ _ _ _ _ _ G _);
      [cbn [shape_of shape_skel]; rewrite !shape_skel_of_dsubst, <- Hs1, <- Hs2; reflexivity
      | rewrite !shape_skel_of_dsubst; exact Hs1 |].
    apply TE_glue_face; [exact (has_ty_wf_ty _ _ _ _ Hty) | apply entails_glue_part_at, Ha].
  - (* the base, at [T] by its face rule *)
    intros m; pose proof (glued_restage sigma _ _ _ _ _ _ _ Rr Hb m) as G.
    replace (ty_dsubst sigma (ty_dsubst1 (dsubst delta r) (TGlue (csubst (dup delta) a) T' f' B'))) with
      (ty_dsubst1 (dsubst (dcomp sigma delta) r) (ty_dsubst (dup sigma) (TGlue (csubst (dup delta) a) T' f' B')))
      in G by (unfold ty_dsubst1; rewrite !ty_dsubst_comp; apply ty_dsubst_ext; intros [| i]; unfold dcomp; deq).
    pose proof (glued_typed _ _ _ _ _ G) as Hty; cbn [ty_dsubst ty_dsubst1] in G, Hty.
    refine (glued_conv _ _ _ _ _ _ _ _ _ G _);
      [cbn [shape_of shape_skel]; rewrite !shape_skel_of_dsubst, <- Hs1, <- Hs2; reflexivity
      | unfold ty_dsubst1; rewrite !shape_skel_of_dsubst; exact Hs1 |].
    apply TE_glue_face; [exact (has_ty_wf_ty _ _ _ _ Hty) | apply entails_glue_part_at, Ha].
Qed.

(** * The composition where [∀z.α] holds *)

(** At a stage where [∀z.α] holds, the composition at the Glue line is
    glued to the value of the composition at [T], where the Kan property
    holds at [T]. *)
Lemma rglued_com_glue_part_at c0 s1 s2 Delta T' f' B' a T f B rho delta r r' c t b Tt Bb sigma n :
  glued_com_at T ->
  shape_skel s1 = shape_skel (shape_of T') -> shape_skel s1 = shape_skel (shape_of T) ->
  shape_skel s2 = shape_skel (shape_of B') ->
  erel rho rho ->
  glued_ty (SGlue c0 s1 s2) (dshift_ctx Delta) (TGlue (csubst (dup delta) a) T' f' B') (TGlue a T f B)
    (venv dshift rho) (dup delta) ->
  kan_ok [] Delta (TGlue (csubst (dup delta) a) T' f' B') (dsubst delta r) (dsubst delta r')
    (csubst delta c) t b ->
  (forall m tau, entails [] (csubst tau (cshift (csubst delta c))) ->
     rglued (SGlue c0 s1 s2) (dctx tau (dshift_ctx Delta))
       (ty_dsubst tau (TGlue (csubst (dup delta) a) T' f' B'))
       (tm_dsubst tau t) (eval m Tt (venv dshift rho) (dup delta) tau)) ->
  (forall m, glued (SGlue c0 s1 s2) Delta
     (ty_dsubst1 (dsubst delta r) (TGlue (csubst (dup delta) a) T' f' B')) b (eval m Bb rho delta)) ->
  decide [] (csubst (dcomp sigma delta) (call a)) = true ->
  rglued (SGlue c0 s1 s2) (dctx sigma Delta)
    (ty_dsubst sigma (ty_dsubst1 (dsubst delta r') (TGlue (csubst (dup delta) a) T' f' B')))
    (tm_dsubst sigma (com (TGlue (csubst (dup delta) a) T' f' B') (dsubst delta r) (dsubst delta r')
       (csubst delta c) t b))
    (eval n (com T r r' c Tt Bb) rho delta sigma).
Proof.
  intros HT Hs1 Hs1c Hs2 Rr GL HK Ht Hb Ha.
  destruct (glued_glue_part_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sigma Hs1 Hs2 Rr GL HK Ht Hb Ha)
    as (GT & K & Ht' & Hb').
  pose proof (HT s1 (dctx sigma Delta) _ (venv sigma rho) (dcomp sigma delta) r r' c _ _ Tt Bb n Hs1c
    ltac:(rewrite shape_skel_of_dsubst; exact Hs1) (erel_venv _ _ _ _ Rr (seq_refl _)) GT K Ht' Hb' dvar)
    as G.
  rewrite dctx_id, ty_dsubst_id, tm_dsubst_id in G.
  apply (rglued_req _ _ _ _ _ _ (rrel_req _ _ (eval_restage0 n _ rho delta sigma _ _ Rr
    (erel_venv _ _ _ _ Rr (seq_refl _)) (seq_refl _)))) in G.
  (* the Glue line restaged, and its composition equal to that at [T] *)
  pose proof (kan_ok_dsubst sigma _ _ _ _ _ _ _ _ HK) as KG.
  cbn [map] in KG; rewrite !dsubst_comp, csubst_comp in KG; fold (dcomp sigma delta) in KG.
  assert (Ha1 : entails [] (call (csubst (dup sigma) (csubst (dup delta) a)))).
  { change (call (csubst (dup sigma) (csubst (dup delta) a))) with (csubst sigma (call (csubst (dup delta) a))).
    replace (csubst sigma (call (csubst (dup delta) a))) with (csubst (dcomp sigma delta) (call a))
      by (unfold dcomp; rewrite <- csubst_comp; reflexivity).
    exact (decide_sound _ _ Ha). }
  pose proof (tm_eq_cof_le _ _ _ _ _ _ (tm_eq_com_glue_all _ _ _ _ _ _ _ _ _ _ _ KG)
    (cof_le_cut _ _ Ha1)) as E.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ KG) as Hc.
  replace (ty_dsubst sigma (ty_dsubst1 (dsubst delta r') (TGlue (csubst (dup delta) a) T' f' B'))) with
    (ty_dsubst1 (dsubst (dcomp sigma delta) r') (ty_dsubst (dup sigma) (TGlue (csubst (dup delta) a) T' f' B')))
    by (unfold ty_dsubst1; rewrite !ty_dsubst_comp; apply ty_dsubst_ext; intros [| i]; unfold dcomp; deq).
  replace (tm_dsubst sigma (com (TGlue (csubst (dup delta) a) T' f' B') (dsubst delta r) (dsubst delta r')
    (csubst delta c) t b)) with
    (com (ty_dsubst (dup sigma) (TGlue (csubst (dup delta) a) T' f' B')) (dsubst (dcomp sigma delta) r)
       (dsubst (dcomp sigma delta) r') (csubst (dcomp sigma delta) c) (tm_dsubst (dup sigma) t)
       (tm_dsubst sigma b))
    by (cbn [tm_dsubst]; rewrite !dsubst_comp, csubst_comp; reflexivity).
  assert (Hs : shape_skel (SGlue c0 s1 s2) = shape_skel (shape_of (ty_dsubst1 (dsubst (dcomp sigma delta) r')
    (ty_dsubst (dup sigma) (TGlue (csubst (dup delta) a) T' f' B')))))
    by (unfold ty_dsubst1; rewrite !shape_skel_of_dsubst; cbn [shape_of shape_skel];
        rewrite <- Hs1, <- Hs2; reflexivity).
  refine (rglued_tm_eq _ _ _ _ _ _ Hs (rglued_conv _ _ _ _ _ _ _ _ _ G _) (E_sym _ _ _ _ _ E) Hc);
    [unfold ty_dsubst1; rewrite !shape_skel_of_dsubst; exact Hs1 | exact Hs |].
  pose proof (has_ty_wf_ty _ _ _ _ Hc) as Hw; cbn [ty_dsubst ty_dsubst1] in Hw |- *.
  apply TE_sym, TE_glue_face; [exact Hw | apply entails_glue_part_at, Ha].
Qed.
