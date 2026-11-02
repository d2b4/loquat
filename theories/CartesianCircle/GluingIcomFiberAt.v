(** The extension of the fiber in C3's incoherent composition at a
    Glue line ([icom_glue], ComGlue.v) at one environment, toward the
    Kan property of the gluing relation at Glue lines
    (GluingComAtLine.v's [glued_com_at] at [TGlue]): where the Glue
    line's cofibration holds at [r'], [contr_extend] of the contraction
    of the fiber over the composition [b'] of the [unglue]s and of
    [glue_to_fiber] of the tube at the target is glued to its value
    ([rglued_icom_fiber_at]), where the Kan property holds at every
    substitution of dimensions in [T] and in [B]. Part (l4c2b4b1) of
    docs/plans/c3-plainness.md.

    Source: Written here, following C3's GluingComGlue.v, whose
    [glued_icom_glue] glues this extension in the glued judgments, here
    at the level of values, as GluingWglueAt.v does for the weak glue,
    for the [icom] of Glue types of Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.7 ([contr_extend_partial], p. 442) and §2.11
    (p. 449).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingWglueAt,
    CartesianCircle.GluingIcomTubeAt, CartesianCircle.GluingComAtSigma,
    CartesianCircle.GluingComAtCoe, CartesianCircle.GluingPaths,
    CartesianCircle.ComGlueTyping, CartesianCircle.FiberTyping,
    CartesianCircle.ComGlueLaws, CartesianInterval.Stability,
    CartesianInterval.Decision, CartesianInterval.InstanceLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stability Decision InstanceLaws.
From Loquat.CartesianCircle Require Export GluingWglueAt GluingIcomTubeAt.
From Loquat.CartesianCircle Require Import GluingComAtSigma GluingComAtCoe GluingPaths ComGlueTyping
  FiberTyping ComGlueLaws.
Import ListNotations.

(** * The extension of the fiber *)

(** Where the Glue line's cofibration holds at [r'], the extension of
    the fiber over [b'] is glued to its value: [contr_extend] at the
    constant line of the fiber, from the contraction that the
    equivalence gives over [b'], and [glue_to_fiber] of the tube where
    its cofibration holds. *)
Lemma rglued_icom_fiber_at c0 s1 s2 Delta a' T' f' B' a T f B rho delta r r' c t b Tt Bb :
  (forall sigma, glued_com_at (ty_dsubst sigma T)) -> (forall sigma, glued_com_at (ty_dsubst sigma B)) ->
  shape_skel s1 = shape_skel (shape_of T') -> shape_skel s1 = shape_skel (shape_of T) ->
  shape_skel s2 = shape_skel (shape_of B') -> shape_skel s2 = shape_skel (shape_of B) ->
  erel rho rho ->
  glued_ty (SGlue c0 s1 s2) (dshift_ctx Delta) (TGlue a' T' f' B') (TGlue a T f B)
    (venv dshift rho) (dup delta) ->
  kan_ok [] Delta (TGlue a' T' f' B') (dsubst delta r) (dsubst delta r') (csubst delta c) t b ->
  (forall m tau, entails [] (csubst tau (cshift (csubst delta c))) ->
     rglued (SGlue c0 s1 s2) (dctx tau (dshift_ctx Delta)) (ty_dsubst tau (TGlue a' T' f' B'))
       (tm_dsubst tau t) (eval m Tt (venv dshift rho) (dup delta) tau)) ->
  (forall m, glued (SGlue c0 s1 s2) Delta (ty_dsubst1 (dsubst delta r) (TGlue a' T' f' B')) b
     (eval m Bb rho delta)) ->
  forall m tau, entails [] (csubst tau (csubst1 (dsubst delta r') a')) ->
  rglued (SSigma s1 (SPath s2)) (dctx tau Delta)
    (ty_dsubst tau (hfiber (ty_dsubst1 (dsubst delta r') T') (ty_dsubst1 (dsubst delta r') B')
       (equiv_fun (tm_dsubst1 (dsubst delta r') f'))
       (com B' (dsubst delta r) (dsubst delta r') (csubst delta c) (unglue a' f' t)
          (unglue (csubst1 (dsubst delta r) a') (tm_dsubst1 (dsubst delta r) f') b))))
    (tm_dsubst tau
       (contr_extend (hfiber (ty_dsubst1 (dsubst delta r') T') (ty_dsubst1 (dsubst delta r') B')
          (equiv_fun (tm_dsubst1 (dsubst delta r') f'))
          (com B' (dsubst delta r) (dsubst delta r') (csubst delta c) (unglue a' f' t)
             (unglue (csubst1 (dsubst delta r) a') (tm_dsubst1 (dsubst delta r) f') b)))
          (app (snd (tm_dsubst1 (dsubst delta r') f'))
             (com B' (dsubst delta r) (dsubst delta r') (csubst delta c) (unglue a' f' t)
                (unglue (csubst1 (dsubst delta r) a') (tm_dsubst1 (dsubst delta r) f') b)))
          (cor (csubst delta c) (ceq (dsubst delta r) (dsubst delta r')))
          (glue_to_fiber (csubst1 (dsubst delta r') a') (tm_dsubst1 (dsubst delta r') f')
             (tsplit (csubst delta c) (tm_dsubst1 (dsubst delta r') t)
                (ceq (dsubst delta r) (dsubst delta r')) b))))
    (eval m (contr_extend (hfiber (ty_dsubst1 r' T) (ty_dsubst1 r' B) (equiv_fun (tm_dsubst1 r' f))
          (com B r r' c (unglue a f Tt) (unglue (csubst1 r a) (tm_dsubst1 r f) Bb)))
          (app (snd (tm_dsubst1 r' f))
             (com B r r' c (unglue a f Tt) (unglue (csubst1 r a) (tm_dsubst1 r f) Bb)))
          (cor c (ceq r r'))
          (glue_to_fiber (csubst1 r' a) (tm_dsubst1 r' f) (tsplit c (tm_dsubst1 r' Tt) (ceq r r') Bb)))
       rho delta tau).
Proof.
  intros HT HB Hs1 Hs1c Hs2 Hs2c Rr GL HK Ht Hb m tau Ha.
  destruct (icom_glue_parts _ _ _ _ _ _ _ _ _ _ _ HK) as (HkB & Hg & Eu & Hx).
  assert (HB0 : glued_com_at B) by (rewrite <- (ty_dsubst_id B); apply HB).
  pose proof (fun n => glued_com_unglue_at c0 s1 s2 Delta a' T' f' B' a T f B rho delta r r' c t b Tt Bb n
    HB0 Hs1 Hs2c Hs2 Rr GL HK Ht Hb) as Gb.
  set (r1 := dsubst delta r) in *; set (r2 := dsubst delta r') in *.
  set (bt := com B' r1 r2 (csubst delta c) (unglue a' f' t)
    (unglue (csubst1 r1 a') (tm_dsubst1 r1 f') b)) in *.
  set (bc := com B r r' c (unglue a f Tt) (unglue (csubst1 r a) (tm_dsubst1 r f) Bb)) in *.
  set (gt := tsplit (csubst delta c) (tm_dsubst1 r2 t) (ceq r1 r2) b) in *.
  set (gc := tsplit c (tm_dsubst1 r' Tt) (ceq r r') Bb).
  set (Dt := dctx tau Delta); set (Et := venv tau rho); set (Dl := dcomp tau delta).
  assert (REt : erel Et Et) by (apply erel_venv; [exact Rr | apply seq_refl]).
  (* the Glue line at [r'], at the stage [tau], where its cofibration holds *)
  pose proof (glued_ty_dsubst tau _ _ _ _ _ _ (glued_ty_line_end _ _ _ _ _ _ r' Rr GL)) as GLt.
  fold Dt Et Dl in GLt; unfold ty_dsubst1 in GLt; cbn [ty_dsubst] in GLt.
  pose proof (Decision.decide_complete _ _ Ha) as Ea.
  pose proof (glued_ty_part _ _ _ _ _ _ _ _ _ _ _ _ _ _ GLt Ea) as GTt.
  pose proof (glued_ty_glue_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ GLt) as GBt.
  pose proof (fun n => glued_ty_equiv_all _ _ _ _ _ _ _ _ _ _ _ _ _ _ n GLt Ea) as GFt.
  pose proof (glued_restage tau _ _ _ _ _ _ _ Rr Gb) as Gbt; fold Dt Et Dl in Gbt.
  pose proof (glued_typed _ _ _ _ _ (Gbt 0)) as Hbt.
  assert (Hst : shape_skel s1 = shape_skel (shape_of (ty_dsubst tau (ty_dsubst (dscons r2 dvar) T'))))
    by (rewrite !shape_skel_of_dsubst; exact Hs1).
  assert (Hsb : shape_skel s2 = shape_skel (shape_of (ty_dsubst tau (ty_dsubst (dscons r2 dvar) B'))))
    by (rewrite !shape_skel_of_dsubst; exact Hs2).
  rewrite tm_dsubst_contr_extend.
  change (cor (csubst delta c) (ceq r1 r2)) with (csubst delta (cor c (ceq r r'))).
  rewrite csubst_comp; change (fun n : nat => dsubst tau (delta n)) with Dl.
  eapply rglued_req; [apply rrel_req, (EvalStage.eval_stage m _ rho delta tau Rr) |]; fold Et Dl.
  refine (rglued_eqs _ _ _ _ _ _ _ _ _
    (glued_contr_extend_eval (SSigma s1 (SPath s2)) Dt _
       (hfiber (ty_dsubst1 r' T) (ty_dsubst1 r' B) (equiv_fun (tm_dsubst1 r' f)) bc)
       _ (app (snd (tm_dsubst1 r' f)) bc) (cor c (ceq r r')) _
       (glue_to_fiber (csubst1 r' a) (tm_dsubst1 r' f) gc) Et Dl REt _ _ _ _ _ _ _ m dvar)
    (dctx_id _) (ty_dsubst_id _) (tm_dsubst_id _) (req_refl _)).
  - unfold ty_dsubst1; rewrite shape_skel_of_dsubst; unfold hfiber; cbn [shape_of shape_skel].
    unfold ty_dshift; rewrite !shape_skel_of_dsubst, !shape_of_ren, !shape_skel_of_dsubst, <- Hs1, <- Hs2.
    reflexivity.
  - unfold ty_dsubst1, hfiber; cbn [shape_of shape_skel].
    unfold ty_dshift; rewrite !shape_skel_of_dsubst, !shape_of_ren, !shape_skel_of_dsubst, <- Hs1c, <- Hs2c.
    reflexivity.
  - assert (HT' : forall sigma, glued_com_at (ty_dsubst sigma (ty_dsubst1 r' T)))
      by (intros sigma; unfold ty_dsubst1; rewrite ty_dsubst_comp; apply HT).
    assert (HB' : forall sigma, glued_com_at (ty_dsubst sigma (ty_dsubst1 r' B)))
      by (intros sigma; unfold ty_dsubst1; rewrite ty_dsubst_comp; apply HB).
    exact (glued_com_at_hfiber _ _ _ _ HT' HB' dshift).
  - (* the fiber, glued as a type *)
    rewrite ty_dsubst_hfiber.
    pose proof (glued_ty_line_wf _ _ _ _ _ _ GLt) as HGt.
    destruct (wf_glue_inv _ _ _ _ _ _ HGt) as (HBw & HTw & Hfw).
    pose proof (proj1 (proj2 judg_cof_le) _ _ _ HTw [] (cof_le_cut _ _ Ha)) as HT0.
    pose proof (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Hfw [] (cof_le_cut _ _ Ha)) as Hf0.
    apply glued_ty_hfiber; [exact Hst | exact Hsb | exact GTt | exact GBt | | | exact Gbt].
    + apply hfiber_wf; [exact HT0 | exact HBw | exact (T_fst _ _ _ _ _ Hf0) | exact Hbt].
    + intros n.
      pose proof GFt as GFs; unfold equiv in GFs; cbn [shape_of] in GFs.
      refine (glued_skel _ _ _ _ _ _ _ (glued_fst_eval _ _ Dt _ _ _ _ Et Dl _ GFs n)); [| reflexivity].
      symmetry; cbn [shape_of shape_skel]; rewrite shape_of_ren; f_equal; [exact Hst | exact Hsb].
  - (* the contraction over [b'] *)
    intros n; rewrite ty_dsubst_hfiber.
    exact (glued_equiv_contr_eval s2 Dt _ _ _ _ _ _ Et Dl REt Hsb GFt Gbt n).
  - (* the tube's fiber, typed where its cofibration holds *)
    pose proof (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ Hx tau) as Hxs; cbn [map] in Hxs.
    change (cor (csubst delta c) (ceq r1 r2)) with (csubst delta (cor c (ceq r r'))) in Hxs.
    rewrite csubst_comp in Hxs; change (fun n => dsubst tau (delta n)) with Dl in Hxs.
    refine (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Hxs _ _).
    intros c' [<- | [<- | []]]; [apply E_hyp; left; reflexivity |].
    apply (entails_weaken [] _ Ha); intros ? [].
  - (* the tube's fiber, glued where its cofibration holds *)
    intros n theta Hth.
    set (P := fun s => entails [] (csubst s (csubst Dl (cor c (ceq r r'))))).
    assert (HP : forall s s', P s -> P (dcomp s' s)) by (intros s s' Hs; exact (entails_nil_comp _ s' s Hs)).
    assert (HPa : forall s, P s -> entails [] (csubst s (csubst tau (csubst (dscons r2 dvar) a'))))
      by (intros s _; rewrite csubst_comp; exact (entails_nil_comp _ s tau Ha)).
    assert (HsG : shape_skel (SGlue c0 s1 s2) = shape_skel (shape_of (TGlue a' T' f' B')))
      by (cbn [shape_of shape_skel]; rewrite <- Hs1, <- Hs2; reflexivity).
    assert (Hu : forall k s, P s -> rglued (SGlue c0 s1 s2) (dctx s Dt)
      (ty_dsubst s (TGlue (csubst tau (csubst (dscons r2 dvar) a')) (ty_dsubst tau (ty_dsubst (dscons r2 dvar) T'))
         (tm_dsubst tau (tm_dsubst (dscons r2 dvar) f')) (ty_dsubst tau (ty_dsubst (dscons r2 dvar) B'))))
      (tm_dsubst s (tm_dsubst tau gt)) (eval k gc Et Dl s)).
    { intros k s Hs.
      assert (Hs' : entails [] (csubst (dcomp s tau) (csubst delta (cor c (ceq r r'))))).
      { replace (csubst (dcomp s tau) (csubst delta (cor c (ceq r r'))))
          with (csubst s (csubst Dl (cor c (ceq r r')))); [exact Hs |].
        unfold Dl; rewrite !csubst_comp; apply csubst_ext; intros i; unfold dcomp; rewrite dsubst_comp;
          reflexivity. }
      refine (rglued_eqs _ _ _ _ _ _ _ _ _
        (rglued_icom_tube_at _ Delta _ rho delta r r' c t b Tt Bb Rr HsG Hg Ht Hb k _ Hs') _ _ _ _).
      - unfold Dt; rewrite dctx_comp; reflexivity.
      - transitivity (ty_dsubst s (ty_dsubst tau (ty_dsubst1 r2 (TGlue a' T' f' B'))));
          [rewrite ty_dsubst_comp; reflexivity | reflexivity].
      - rewrite tm_dsubst_comp; reflexivity.
      - apply rrel_req, rrel_sym, eval_restage;
          [exact Rr | apply erel_venv; [exact Rr | apply seq_refl] | apply seq_refl]. }
    pose proof (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ (glued_typed _ _ _ _ _ (Gbt 0)) theta) as Hvt.
    cbn [map] in Hvt.
    pose proof (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ Eu tau) as Eut.
    pose proof (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ Eut theta) as Euth.
    cbn [map] in Euth.
    assert (Hth' : entails [] (csubst theta (csubst tau (cor (csubst delta c) (ceq r1 r2))))).
    { replace (csubst theta (csubst tau (cor (csubst delta c) (ceq r1 r2))))
        with (csubst theta (csubst Dl (cor c (ceq r r')))); [exact Hth |].
      change (cor (csubst delta c) (ceq r1 r2)) with (csubst delta (cor c (ceq r r'))).
      unfold Dl; rewrite (csubst_comp tau delta); reflexivity. }
    pose proof (rglued_glue_to_fiber_eval P c0 s1 s2 Dt _ _ _ _ _ _ _ _ Et Dl (tm_dsubst tau gt) gc
      (tm_dsubst tau bt) n theta HP HPa Hst Hsb REt GLt Hu Hvt (tm_eq_cut _ _ _ _ _ Euth Hth') Hth) as G.
    rewrite ty_dsubst_hfiber, tm_dsubst_glue_to_fiber.
    refine (proj1 (rglued_skel _ _ _ _ _ _ _) G).
    symmetry; unfold hfiber; cbn [shape_of shape_skel]; f_equal; [exact Hst |].
    unfold ty_dshift; rewrite shape_skel_of_dsubst, shape_of_ren; rewrite Hsb; reflexivity.
Qed.
