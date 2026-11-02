(** The rule of [com] at a valid Glue line of C3 in the glued
    judgments (GluingSemantic.v), from the rule at valid lines smaller
    than it, for the induction on the size of lines of GluingCom.v: the
    validity (GluingValid.v) of the lines that GluingComGlueRule.v's
    [glued_com_rule_glue_of] composes in, and the rule at the constant
    line of a fiber, larger than the Glue line, through the rules at Σ
    and path lines. [T] is valid under the line's cofibration [α] and
    so, by [gkv_cof_le], where [∀z.α] holds; [T] and [B] at [r'] and
    their constant lines are instances of the line; a fiber's path
    line is valid since its endpoints, the equivalence's function
    applied to a glued point and the point it is over, are glued. Part
    (d6d3) of C3's Dec (docs/plans/c3-dec.md).

    Source: Written here, following C2's GluingComGlueValid.v
    (CartesianGlue), unchanged but for its imports, and through it C2's
    GluingComGlueRule.v, GluingComSigma.v and GluingComPath.v, for the
    Kan operation of Glue types of Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.11 (pp. 448–449), toward Hu, Jang and Pientka,
    Normalization by evaluation for modal dependent type theory, JFP 33,
    2023, §7.5 (Theorem 7.4, the fundamental theorem, p. 36).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingComGlueRule, CartesianCircle.GluingPiSigma,
    CartesianCircle.ComGlueTyping, CartesianCircle.Injectivity,
    CartesianCircle.NormalForms, CartesianCircle.ContextLaws,
    CartesianCircle.SubstLaws, CartesianCircle.SyntaxLaws,
    CartesianCircle.DimStability, CartesianInterval.Stability,
    CartesianInterval.NormalEquiv, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianInterval Require Import Stability NormalEquiv.
From Loquat.CartesianCircle Require Export GluingComGlueRule.
From Loquat.CartesianCircle Require Import GluingPiSigma ComGlueTyping Injectivity NormalForms
  ContextLaws SubstLaws SyntaxLaws DimStability.
Import ListNotations.

(** * Valid lines *)

(** A valid line at a dimension. *)
Lemma gline_at phi Gamma A r :
  wf_ctx phi Gamma -> gline phi Gamma A -> gkv phi (ty_dsubst1 r A) Gamma dvar var.
Proof.
  intros HD H; unfold gline in H.
  apply (gkv_dsubst (dscons r dvar) _ _ _ _ _ H);
    [rewrite cshift_ctx_dsubst1; apply cof_le_refl | rewrite dshift_ctx_dsubst1; apply ren_ok_id |
     exact HD].
Qed.

(** The constant line of a valid type. *)
Lemma gline_const psi Gamma A :
  wf_ctx psi Gamma -> gkv psi A Gamma dvar var -> gline psi Gamma (ty_dshift A).
Proof.
  intros HD H; unfold gline.
  apply (gkv_dsubst dshift _ _ _ _ _ H);
    [apply cof_le_refl | rewrite dctx_dshift; apply ren_ok_id | exact (wf_ctx_dshift _ _ HD)].
Qed.

(** A line of paths whose line is valid and whose endpoints are glued. *)
Lemma gline_path_intro psi Gamma L e0 e1 :
  gline (cshift_ctx psi) (dshift_ctx Gamma) L ->
  glued_has_ty (cshift_ctx psi) (dshift_ctx Gamma) e0 (ty_dsubst1 d0 L) ->
  glued_has_ty (cshift_ctx psi) (dshift_ctx Gamma) e1 (ty_dsubst1 d1 L) ->
  gline psi Gamma (TPath L e0 e1).
Proof.
  intros H G0 G1; unfold gline in *; cbn [gkv].
  rewrite !tm_dsubst_id, !tm_subst_id, !ty_dsubst_id, !ty_subst_id.
  split; [| split; assumption].
  refine (gkv_ext _ _ _ _ _ _ _ _ _ H); intros [| n]; reflexivity.
Qed.

(** * The fibers *)

(** The path line of the constant line of a fiber, at a point. *)
Lemma hfiber_path_subst1 Y g v u :
  ty_subst1 u (ty_dshift (TPath (ty_dshift (ty_ren S Y)) (app (tm_ren S g) (var 0)) (tm_ren S v)))
  = TPath (ty_dshift (ty_dshift Y)) (app (tm_dshift g) u) (tm_dshift v).
Proof.
  unfold ty_subst1, ty_dshift; cbn [ty_dsubst ty_subst tm_dsubst tm_subst].
  rewrite !ty_dsubst_ren, !tm_dsubst_ren, ty_subst_ren, !tm_subst_ren.
  assert (Et : forall t, tm_subst (fun n => scons u var (S n)) t = t)
    by (intros t; rewrite (tm_subst_ext _ _ var) by reflexivity; apply tm_subst_id).
  rewrite (ty_subst_ext _ _ var) by reflexivity.
  rewrite ty_subst_id, !Et, !ty_dsubst_comp; cbn [scons].
  f_equal; apply ty_dsubst_ext; reflexivity.
Qed.

(** The rule at the constant line of a fiber of [g : X → Y] over a
    glued [v], from the rules at the constant line of [X], at its
    filler's line, and at the constant lines of paths in [Y]. *)
Lemma glued_com_rule_fiber psi Gamma X Y g v :
  has_ty psi Gamma v Y -> glued_has_ty psi Gamma v Y ->
  gkv psi X Gamma dvar var -> gkv psi Y Gamma dvar var ->
  has_ty psi Gamma g (TPi X (ty_ren S Y)) -> glued_has_ty psi Gamma g (TPi X (ty_ren S Y)) ->
  (forall psi' Delta A, ty_size A <= ty_size X + ty_size Y -> gline psi' Delta A ->
   glued_com_rule psi' Delta A) ->
  glued_com_rule psi Gamma (ty_dshift (hfiber X Y g v)).
Proof.
  intros Hv Gv HX HY Hg Gg IH.
  pose proof (has_ty_wf_ctx _ _ _ _ Hv) as HD; pose proof (wf_ctx_dshift _ _ HD) as HD'.
  pose proof (ty_size_pos X) as PX; pose proof (ty_size_pos Y) as PY.
  pose proof (gline_const _ _ _ HD HX) as LX.
  change (glued_com_rule psi Gamma (TSigma (ty_dshift X)
    (ty_dshift (TPath (ty_dshift (ty_ren S Y)) (app (tm_ren S g) (var 0)) (tm_ren S v))))).
  apply glued_com_rule_sigma_of.
  - refine (IH _ _ _ _ LX); unfold ty_dshift; rewrite ty_size_dsubst; lia.
  - refine (IH _ _ _ _ (gline_fill _ _ _ HD' LX)); unfold ty_dshift; rewrite !ty_size_dsubst; lia.
  - intros u Hu Gu; rewrite hfiber_path_subst1.
    apply IH; [cbn [ty_size]; unfold ty_dshift; rewrite !ty_size_dsubst; lia |].
    apply gline_path_intro; rewrite ?ty_dsubst1_shift.
    + exact (gline_const _ _ _ HD' (gline_const _ _ _ HD HY)).
    + pose proof (glued_has_ty_dsubst dshift _ _ _ _ Gg) as Gg'.
      rewrite dctx_dshift in Gg'; cbn [ty_dsubst] in Gg'.
      pose proof (has_ty_dshift _ _ _ _ Hg) as Hg'; unfold ty_dshift in Hg'; cbn [ty_dsubst] in Hg'.
      pose proof (glued_T_app _ _ _ _ _ _ Gg' Gu (T_app _ _ _ _ _ _ Hg' Hu)) as G.
      now rewrite ty_dsubst_ren, ty_subst1_shift in G.
    + pose proof (glued_has_ty_dsubst dshift _ _ _ _ Gv) as G; rewrite dctx_dshift in G; exact G.
Qed.

(** * The rule at a Glue line *)

(** The rule of [com] at a valid Glue line, given the rule at every
    valid line smaller than it. *)
Theorem glued_com_rule_glue phi Gamma a T f B :
  gline phi Gamma (TGlue a T f B) ->
  (forall psi Delta A, ty_size A < ty_size (TGlue a T f B) -> gline psi Delta A ->
   glued_com_rule psi Delta A) ->
  glued_com_rule phi Gamma (TGlue a T f B).
Proof.
  intros HL IH r r' c t b Hk.
  pose proof Hk as (HG & _ & Hb & _).
  pose proof (wf_ty_wf_ctx _ _ _ HG) as HD; pose proof (has_ty_wf_ctx _ _ _ _ Hb) as HD0.
  pose proof (ty_size_pos T) as PT; pose proof (ty_size_pos B) as PB.
  pose proof HL as HL'; unfold gline in HL'; cbn [gkv] in HL'; destruct HL' as (HT & HB & _).
  rewrite csubst_id in HT.
  (* [T] where [∀z.α] holds *)
  assert (HDa : wf_ctx (cshift_ctx (call a :: phi)) (dshift_ctx Gamma))
    by (apply (proj1 judg_cof_le _ _ HD), cof_le_tl).
  assert (LT : gline (call a :: phi) Gamma T).
  { unfold gline; apply (gkv_cof_le _ _ _ _ _ _ HT); [| exact HDa].
    apply cof_le_swap, entails_all_shift. }
  clear Hb; revert r r' c t b Hk; apply (glued_com_rule_glue_of _ _ _ _ _ _ HL).
  - refine (IH _ _ _ _ LT); cbn [ty_size]; lia.
  - refine (IH _ _ _ _ (gline_fill _ _ _ HDa LT)); rewrite ty_size_dsubst; cbn [ty_size]; lia.
  - refine (IH _ _ _ _ HB); cbn [ty_size]; lia.
  - intros r'; refine (IH _ _ _ _ (gline_const _ _ _ HD0 (gline_at _ _ _ r' HD0 HB))).
    unfold ty_dshift, ty_dsubst1; rewrite !ty_size_dsubst; cbn [ty_size]; lia.
  - (* the constant line of a fiber *)
    intros r' v Hv Gv; pose proof (has_ty_wf_ctx _ _ _ _ Hv) as HDv.
    pose proof (wf_ty_dsubst1 _ _ _ r' HG) as HGr.
    unfold ty_dsubst1 at 1 in HGr; cbn [ty_dsubst] in HGr.
    destruct (wf_glue_inv _ _ _ _ _ _ HGr) as (_ & _ & Hf').
    pose proof HL as HL'; unfold gline in HL'; cbn [gkv] in HL'; destruct HL' as (_ & _ & Gf).
    rewrite csubst_id, tm_dsubst_id, tm_subst_id, ty_dsubst_id, ty_subst_id in Gf.
    pose proof (glued_has_ty_dsubst (dscons r' dvar) _ _ _ _ Gf) as Gf'.
    cbn [map] in Gf'; rewrite cshift_ctx_dsubst1, dshift_ctx_dsubst1 in Gf'.
    rewrite ty_dsubst_equiv in Gf'.
    unfold ty_dsubst1, tm_dsubst1, csubst1 in Hv, Gv, HDv |- *.
    apply glued_com_rule_fiber; [exact Hv | exact Gv | | | eapply T_fst, Hf' |
      exact (glued_T_fst _ _ _ _ _ Gf' (T_fst _ _ _ _ _ Hf')) |].
    + apply (gkv_dsubst (dscons r' dvar) _ _ _ _ _ HT);
        [cbn [map]; rewrite cshift_ctx_dsubst1; apply cof_le_refl |
         rewrite dshift_ctx_dsubst1; apply ren_ok_id | exact HDv].
    + exact (gkv_cof_le _ _ _ _ _ _ (gline_at _ _ _ r' HD0 HB) (cof_le_tl _ _) HDv).
    + intros psi Delta A HA; apply IH; cbn [ty_size]; rewrite !ty_size_dsubst in HA; lia.
Qed.
