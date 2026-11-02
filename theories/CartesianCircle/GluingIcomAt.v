(** C3's incoherent composition at a Glue line ([icom_glue], ComGlue.v)
    at one environment, toward the Kan property of the gluing relation
    at Glue lines (GluingComAtLine.v's [glued_com_at] at [TGlue]):
    where the Kan property holds at every substitution of dimensions in
    [T] and in [B], [icom_glue] is glued to its value
    ([glued_icom_glue_eval]), the weak glue (GluingWglueAt.v) of the
    extension of the fiber (GluingIcomFiberAt.v), of the composition
    [b'] of the [unglue]s (GluingComAtUnglue.v) and of the tube at the
    target (GluingIcomTubeAt.v). The Glue line's cofibration is the
    code's under the stage, as [glued_wglue_eval] asks. Part (l4c2b4b2)
    of docs/plans/c3-plainness.md.

    Source: Written here, following C3's GluingComGlue.v, whose
    [glued_icom_glue] proves this in the glued judgments, here at the
    level of values, for the [icom] of Glue types of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.11 (p. 449).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingIcomFiberAt,
    CartesianCircle.ComGlueTyping, CartesianCircle.FiberTyping,
    CartesianCircle.GluingComAtCoe, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export GluingIcomFiberAt.
From Loquat.CartesianCircle Require Import ComGlueTyping FiberTyping GluingComAtCoe.
Import ListNotations.

(** * The incoherent composition *)

(** [icom_glue] glued to its value at a Glue line whose cofibration is
    the code's under the stage, where the Kan property holds at every
    substitution of dimensions in [T] and in [B]: the weak glue of the
    extension of the fiber, of [b'] and of the tube at the target. *)
Lemma glued_icom_glue_eval c0 s1 s2 Delta T' f' B' a T f B rho delta r r' c t b Tt Bb :
  (forall sigma, glued_com_at (ty_dsubst sigma T)) -> (forall sigma, glued_com_at (ty_dsubst sigma B)) ->
  shape_skel s1 = shape_skel (shape_of T') -> shape_skel s1 = shape_skel (shape_of T) ->
  shape_skel s2 = shape_skel (shape_of B') -> shape_skel s2 = shape_skel (shape_of B) ->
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
  forall n, glued (SGlue c0 s1 s2) Delta
    (ty_dsubst1 (dsubst delta r') (TGlue (csubst (dup delta) a) T' f' B'))
    (icom_glue (csubst (dup delta) a) T' f' B' (dsubst delta r) (dsubst delta r') (csubst delta c) t b)
    (eval n (icom_glue a T f B r r' c Tt Bb) rho delta).
Proof.
  intros HT HB Hs1 Hs1c Hs2 Hs2c Rr GL HK Ht Hb n.
  pose proof (rglued_icom_fiber_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HT HB Hs1 Hs1c Hs2 Hs2c Rr
    GL HK Ht Hb) as Gh.
  destruct (icom_glue_parts _ _ _ _ _ _ _ _ _ _ _ HK) as (HkB & Hg & Eu & Hx).
  assert (HB0 : glued_com_at B) by (rewrite <- (ty_dsubst_id B); apply HB).
  pose proof (fun m => glued_com_unglue_at c0 s1 s2 Delta _ T' f' B' a T f B rho delta r r' c t b Tt Bb m
    HB0 Hs1 Hs2c Hs2 Rr GL HK Ht Hb) as Gb.
  pose proof (glued_ty_line_end _ _ _ _ _ _ r' Rr GL) as GLr.
  assert (HsG : shape_skel (SGlue c0 s1 s2) = shape_skel (shape_of (TGlue (csubst (dup delta) a) T' f' B')))
    by (cbn [shape_of shape_skel]; rewrite <- Hs1, <- Hs2; reflexivity).
  pose proof (rglued_icom_tube_at _ _ _ _ _ _ _ _ _ _ Tt Bb Rr HsG Hg Ht Hb) as Gg.
  assert (Ea : csubst1 (dsubst delta r') (csubst (dup delta) a) = csubst delta (csubst1 r' a))
    by (unfold csubst1; rewrite !csubst_comp; apply csubst_ext; intros [| i]; unfold dcomp; deq).
  unfold icom_glue; cbv zeta.
  set (r2 := dsubst delta r') in *.
  change (ty_dsubst1 r2 (TGlue (csubst (dup delta) a) T' f' B')) with
    (TGlue (csubst1 r2 (csubst (dup delta) a)) (ty_dsubst1 r2 T') (tm_dsubst1 r2 f') (ty_dsubst1 r2 B'))
    in GLr |- *.
  change (ty_dsubst1 r' (TGlue a T f B)) with
    (TGlue (csubst1 r' a) (ty_dsubst1 r' T) (tm_dsubst1 r' f) (ty_dsubst1 r' B)) in GLr.
  rewrite Ea in GLr, Hg, Eu, Hx, Gh |- *.
  assert (Gg' : forall m tau, entails [] (csubst tau (csubst delta (cor c (ceq r r')))) ->
    rglued (SGlue c0 s1 s2) (dctx tau Delta)
      (ty_dsubst tau (TGlue (csubst delta (csubst1 r' a)) (ty_dsubst1 r2 T') (tm_dsubst1 r2 f')
         (ty_dsubst1 r2 B')))
      (tm_dsubst tau (tsplit (csubst delta c) (tm_dsubst1 r2 t) (ceq (dsubst delta r) r2) b))
      (eval m (tsplit c (tm_dsubst1 r' Tt) (ceq r r') Bb) rho delta tau))
    by (intros m tau H; rewrite <- Ea; exact (Gg m tau H)).
  (* the extension of the fiber, typed *)
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ HkB) as Hb'.
  destruct (wf_glue_inv _ _ _ _ _ _ (glued_ty_line_wf _ _ _ _ _ _ GLr)) as (HBw & HTw & Hfw).
  assert (Hb'a : has_ty [csubst delta (csubst1 r' a)] Delta
    (com B' (dsubst delta r) r2 (csubst delta c) (unglue (csubst (dup delta) a) f' t)
       (unglue (csubst1 (dsubst delta r) (csubst (dup delta) a)) (tm_dsubst1 (dsubst delta r) f') b))
    (ty_dsubst1 r2 B')) by (eapply has_ty_incl; [exact Hb' | intros ? []]).
  assert (HA : wf_ty [csubst delta (csubst1 r' a)] Delta (hfiber (ty_dsubst1 r2 T') (ty_dsubst1 r2 B')
    (equiv_fun (tm_dsubst1 r2 f'))
    (com B' (dsubst delta r) r2 (csubst delta c) (unglue (csubst (dup delta) a) f' t)
       (unglue (csubst1 (dsubst delta r) (csubst (dup delta) a)) (tm_dsubst1 (dsubst delta r) f') b))))
    by (apply hfiber_wf; [exact HTw | eapply wf_ty_incl; [exact HBw | intros ? []] |
        exact (T_fst _ _ _ _ _ Hfw) | exact Hb'a]).
  pose proof (has_ty_equiv_contr _ _ _ _ _ _ Hfw Hb'a) as Hc.
  destruct (has_ty_contr_extend _ _ _ _ _ _ HA Hc Hx) as [Hh Eh].
  assert (IHB : glued_com_at (ty_dshift (ty_dsubst1 r' B)))
    by (unfold ty_dshift, ty_dsubst1; rewrite ty_dsubst_comp; apply HB).
  refine (glued_wglue_eval c0 s1 s2 Delta (csubst1 r' a) _ _ _ (ty_dsubst1 r' T) (tm_dsubst1 r' f)
    (ty_dsubst1 r' B) _ _ _ _ (cor c (ceq r r')) _ _ rho delta Rr _ _ _ IHB GLr Hh Hb' Hg Eu Eh Gh Gb Gg' n).
  - unfold ty_dsubst1; rewrite shape_skel_of_dsubst; exact Hs1.
  - unfold ty_dsubst1; rewrite shape_skel_of_dsubst; exact Hs2.
  - unfold ty_dsubst1; rewrite shape_skel_of_dsubst; exact Hs2c.
Qed.
