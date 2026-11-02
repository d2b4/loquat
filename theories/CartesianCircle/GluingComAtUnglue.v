(** The composition of the [unglue]s at one environment, toward the
    Kan property of C3's gluing relation at Glue lines
    (GluingComAtLine.v's [glued_com_at] at [TGlue]): a glued line is
    glued at its endpoints ([glued_ty_line_end]), and where the
    property holds at the line's base [B], the composition in [B] of
    the [unglue]s of a tube and a base glued at the Glue line, which
    [icom_glue] (ComGlue.v) composes first, is glued to its value
    ([glued_com_unglue_at]); the tube's [unglue] is glued at the
    stages where the composition's cofibration holds by
    GluingReflectionLaws.v's [rglued_unglue_at]. Part (l4c2a) of
    docs/plans/c3-plainness.md.

    Source: Written here, following C3's GluingComGlue.v, whose
    [glued_icom_glue] glues this composition by the rule of [com] at
    [B] in the glued judgments, here at the level of values, as
    GluingComAtPi.v does for Π lines, for the Kan operation of Glue
    types of Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and
    Licata, Syntax and models of Cartesian cubical type theory,
    Mathematical Structures in Computer Science 31, 2021, published
    version, §2.11 (pp. 448–449).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingComAtLine,
    CartesianCircle.GluingReflectionLaws, CartesianCircle.ContextLaws,
    CartesianCircle.EvalStageExt, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export GluingComAtLine.
From Loquat.CartesianCircle Require Import GluingReflectionLaws ContextLaws EvalStageExt.
Import ListNotations.

(** * The line at an endpoint *)

(** A line glued under the environment and stage shifted past its
    dimension is glued at each endpoint. *)
Lemma glued_ty_line_end s Delta A' A rho delta r :
  erel rho rho -> glued_ty s (dshift_ctx Delta) A' A (venv dshift rho) (dup delta) ->
  glued_ty s Delta (ty_dsubst1 (dsubst delta r) A') (ty_dsubst1 r A) rho delta.
Proof.
  intros Rr GL.
  pose proof (glued_ty_dsubst (dscons (dsubst delta r) dvar) _ _ _ _ _ _ GL) as G.
  rewrite <- dctx_dshift, dctx_comp in G.
  rewrite (dctx_ext _ dvar Delta) in G by (intros i; unfold dcomp; deq).
  rewrite dctx_id in G.
  apply (glued_ty_code_dsubst _ _ _ _ (dscons r dvar) _ _
    (dcomp (dscons (dsubst delta r) dvar) (dup delta))).
  - intros [| i]; unfold dcomp; deq.
  - refine (glued_ty_ext _ _ _ _ _ _ _ _ G Rr _ (seq_refl _)).
    apply env_req_of_erel, (erel_venv1 rho (dscons (dsubst delta r) dvar) dshift dvar Rr).
    intros i; unfold dcomp; deq.
Qed.

(** * The composition of the [unglue]s *)

(** The composition in [B] of the [unglue]s of a composition's tube
    and base at a Glue line, glued to its value where the Kan property
    holds at [B]. *)
Lemma glued_com_unglue_at c0 s1 s2 Delta a' T' f' B' a T f B rho delta r r' c t b Tt Bb n :
  glued_com_at B ->
  shape_skel s1 = shape_skel (shape_of T') ->
  shape_skel s2 = shape_skel (shape_of B) -> shape_skel s2 = shape_skel (shape_of B') ->
  erel rho rho ->
  glued_ty (SGlue c0 s1 s2) (dshift_ctx Delta) (TGlue a' T' f' B') (TGlue a T f B)
    (venv dshift rho) (dup delta) ->
  kan_ok [] Delta (TGlue a' T' f' B') (dsubst delta r) (dsubst delta r') (csubst delta c) t b ->
  (forall m tau, entails [] (csubst tau (cshift (csubst delta c))) ->
     rglued (SGlue c0 s1 s2) (dctx tau (dshift_ctx Delta)) (ty_dsubst tau (TGlue a' T' f' B'))
       (tm_dsubst tau t) (eval m Tt (venv dshift rho) (dup delta) tau)) ->
  (forall m, glued (SGlue c0 s1 s2) Delta (ty_dsubst1 (dsubst delta r) (TGlue a' T' f' B')) b
     (eval m Bb rho delta)) ->
  glued s2 Delta (ty_dsubst1 (dsubst delta r') B')
    (com B' (dsubst delta r) (dsubst delta r') (csubst delta c) (unglue a' f' t)
       (unglue (csubst1 (dsubst delta r) a') (tm_dsubst1 (dsubst delta r) f') b))
    (eval n (com B r r' c (unglue a f Tt) (unglue (csubst1 r a) (tm_dsubst1 r f) Bb)) rho delta).
Proof.
  intros IHB Hs1 Hs2 Hs2' Rr GL HK Ht Hb.
  apply (IHB s2 Delta B' rho delta r r' c); [exact Hs2 | exact Hs2' | exact Rr | | | |].
  - exact (glued_ty_glue_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ GL).
  - exact (proj1 (icom_glue_parts _ _ _ _ _ _ _ _ _ _ _ HK)).
  - intros m tau Hc.
    assert (HP : forall tau0 tau', entails [] (csubst tau0 (cshift (csubst delta c))) ->
                   entails [] (csubst (dcomp tau' tau0) (cshift (csubst delta c))))
      by (intros tau0 tau' H; pose proof (entails_subst _ _ H tau') as H';
          rewrite csubst_comp in H'; exact H').
    (* [unglue]'s reading takes one step of fuel *)
    destruct m as [| m']; [set (k := 0) | set (k := m')];
      exact (rglued_unglue_at (fun tau => entails [] (csubst tau (cshift (csubst delta c))))
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k tau HP Hs1 Hs2' GL (Ht k)
        (proj1 (eval_vrel k) Tt _ _ _ _ (erel_venv _ _ _ _ Rr (seq_refl _)) (seq_refl _)) Hc).
  - intros m.
    pose proof (glued_ty_line_end _ _ _ _ _ _ r Rr GL) as GLr.
    unfold ty_dsubst1 in GLr, Hb; cbn [ty_dsubst] in GLr, Hb.
    assert (Hs1r : shape_skel s1 = shape_skel (shape_of (ty_dsubst (dscons (dsubst delta r) dvar) T')))
      by (rewrite shape_skel_of_dsubst; exact Hs1).
    assert (Hs2r : shape_skel s2 = shape_skel (shape_of (ty_dsubst (dscons (dsubst delta r) dvar) B')))
      by (rewrite shape_skel_of_dsubst; exact Hs2').
    destruct m as [| m']; [set (k := 0) | set (k := m')];
      exact (glued_unglue_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k Hs1r Hs2r GLr (Hb k)
        (proj1 (eval_vrel k) Bb _ _ _ _ Rr (seq_refl _))).
Qed.
