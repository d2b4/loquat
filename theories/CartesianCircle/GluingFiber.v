(** The fibers of C3's Glue types in the glued judgments
    (GluingSemantic.v), toward the rule of [com] at a Glue line:
    FiberTyping.v's lemmas read in the glued judgments. A contraction
    joins its centre to each element; the extension [contr_extend] of
    a partial element of a contractible type, a homogeneous composition
    in that type, is glued where the rule of [com] holds at the type's
    constant line; where the cofibration holds, [glue_to_fiber] puts an
    element of a Glue type in the fiber of its equivalence over its
    [unglue]; an equivalence's second component contracts each fiber;
    and weak glue [wglue], a [glue] whose base is a homogeneous
    composition in [B], is glued where the rule holds at [B]'s constant
    line. Part (d6d3) of C3's Dec (docs/plans/c3-dec.md).

    Source: Written here, following C2's GluingFiber.v (CartesianGlue),
    unchanged but for its imports, and through it C2's FiberTyping.v and
    WeakGlueTyping.v, for the steps of the Kan operation of Glue types
    of Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
    Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version, §2.7
    ([contr_extend_partial], p. 442) and §2.11 ([wglue], p. 448), toward
    Hu, Jang and Pientka, Normalization by evaluation for modal
    dependent type theory, JFP 33, 2023, §7.5 (Theorem 7.4, the
    fundamental theorem, p. 36).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingComPi, CartesianCircle.FiberTyping,
    CartesianCircle.WeakGlueTyping, CartesianCircle.TypingInversion,
    CartesianCircle.GluingPiSigma, CartesianCircle.GluingPaths,
    CartesianCircle.GluingGlue, CartesianCircle.GluingCof, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export GluingComPi.
From Loquat.CartesianCircle Require Import FiberTyping WeakGlueTyping TypingInversion GluingPiSigma
  GluingPaths GluingGlue GluingCof.
Import ListNotations.

(** * Paths of a contraction *)

(** A glued contraction [c] of [A] joins its centre to any glued [x]. *)
Lemma glued_contr_path phi Gamma A c x :
  has_ty phi Gamma c (contractible A) -> has_ty phi Gamma x A ->
  glued_has_ty phi Gamma c (contractible A) -> glued_has_ty phi Gamma x A ->
  glued_has_ty phi Gamma (app (snd c) x) (TPath (ty_dshift A) (fst c) x).
Proof.
  intros Hc Hx Gc Gx.
  pose proof (has_ty_contr_path _ _ _ _ _ Hc Hx) as H.
  rewrite <- contr_path_ty in H |- *.
  apply (glued_T_app _ _ A); [| exact Gx | exact H].
  pose proof (T_snd _ _ _ _ _ Hc) as Hs; pose proof (glued_T_snd _ _ _ _ _ Gc Hs) as Gs.
  unfold ty_subst1 in Gs; cbn [ty_subst] in Gs.
  rewrite ty_subst_ren, ty_subst_id in Gs; exact Gs.
Qed.

(** A glued path in a type that does not depend on its dimension,
    applied to a fresh dimension. *)
Lemma glued_papp_shift phi Gamma A a0 a1 p :
  has_ty phi Gamma p (TPath (ty_dshift A) a0 a1) ->
  glued_has_ty phi Gamma p (TPath (ty_dshift A) a0 a1) ->
  glued_has_ty (cshift_ctx phi) (dshift_ctx Gamma) (papp (tm_dshift p) (dvar 0)) (ty_dshift A).
Proof.
  intros Hp Gp; pose proof (has_ty_papp_shift _ _ _ _ _ _ Hp) as H.
  pose proof (glued_has_ty_dsubst dshift _ _ _ _ Gp) as G.
  pose proof (glued_T_papp _ _ _ _ _ _ (dvar 0) G) as G'.
  rewrite ty_dsubst1_fill in G'; exact (G' H).
Qed.

(** * Extension of a partial element of a contractible type *)

(** [contr_extend] is glued where the rule of [com] holds at the
    constant line of [A]. *)
Lemma glued_contr_extend phi Gamma A c b x :
  wf_ty phi Gamma A -> has_ty phi Gamma c (contractible A) -> has_ty (b :: phi) Gamma x A ->
  glued_has_ty phi Gamma c (contractible A) -> glued_has_ty (b :: phi) Gamma x A ->
  glued_com_rule phi Gamma (ty_dshift A) ->
  glued_has_ty phi Gamma (contr_extend A c b x) A.
Proof.
  intros HA Hc Hx Gc Gx R.
  pose proof (kan_ok_contr_extend _ _ _ _ _ _ HA Hc Hx) as Hk.
  assert (Hc' : has_ty (b :: phi) Gamma c (contractible A)) by now apply has_ty_cof_weaken.
  assert (Gc' : glued_has_ty (b :: phi) Gamma c (contractible A))
    by exact (glued_has_ty_cof_le _ _ _ _ _ Gc (cof_le_tl _ _)).
  pose proof (glued_contr_path _ _ _ _ _ Hc' Hx Gc' Gx) as Gp.
  pose proof (has_ty_contr_path _ _ _ _ _ Hc' Hx) as Hp.
  pose proof (glued_papp_shift _ _ _ _ _ _ Hp Gp) as Gt.
  pose proof (glued_T_fst _ _ _ _ _ Gc (T_fst _ _ _ _ _ Hc)) as Gb.
  rewrite <- ty_dsubst1_shift with (r := d0) in Gb.
  pose proof (R _ _ _ _ _ Hk Gt Gb) as G.
  rewrite ty_dsubst1_shift in G; exact G.
Qed.

(** * The fiber of an element of a Glue type *)

(** Where [α] holds, [glue_to_fiber a f g] is glued in the fiber of [f]
    over [v] when [unglue a f g] is [v]. *)
Lemma glued_glue_to_fiber phi Gamma a T f B g v :
  wf_ty phi Gamma (TGlue a T f B) -> entails phi a ->
  has_ty phi Gamma g (TGlue a T f B) -> has_ty phi Gamma v B ->
  tm_eq phi Gamma (unglue a f g) v B ->
  glued_has_ty (a :: phi) Gamma f (equiv T B) -> glued_has_ty phi Gamma g (TGlue a T f B) ->
  glued_has_ty phi Gamma (glue_to_fiber a f g) (hfiber T B (equiv_fun f) v).
Proof.
  intros HG Ha Hg Hv Ev Gf Gg.
  destruct (glue_to_fiber_parts _ _ _ _ _ _ _ _ HG Ha Hg Hv Ev) as (HT & HP & HgT & Hp).
  destruct (wf_glue_inv _ _ _ _ _ _ HG) as (_ & _ & Hf).
  apply glued_T_pair; [exact HT | exact HP | exact HgT | now rewrite hfiber_path_ty |
    exact (glued_T_conv _ _ _ _ _ Gg (TE_glue_face _ _ _ _ _ _ HG Ha)) |].
  rewrite hfiber_path_ty; apply (glued_T_plam _ _ _ _ _ _ Hp).
  exact (glued_has_ty_dsubst dshift _ _ _ _ (glued_T_unglue _ _ _ _ _ _ _ Hf Hg Gf Gg)).
Qed.

(** * Contractions of fibers *)

(** The second component of a glued equivalence at a glued [v] is a
    glued contraction of the fiber over [v]. *)
Lemma glued_equiv_contr phi Gamma T B f v :
  has_ty phi Gamma f (equiv T B) -> has_ty phi Gamma v B ->
  glued_has_ty phi Gamma f (equiv T B) -> glued_has_ty phi Gamma v B ->
  glued_has_ty phi Gamma (app (snd f) v) (contractible (hfiber T B (equiv_fun f) v)).
Proof.
  intros Hf Hv Gf Gv; pose proof (has_ty_equiv_contr _ _ _ _ _ _ Hf Hv) as H.
  pose proof (T_snd _ _ _ _ _ Hf) as Hs; pose proof (glued_T_snd _ _ _ _ _ Gf Hs) as Gs.
  unfold ty_subst1 at 1 in Gs; cbn [ty_subst] in Gs.
  rewrite ty_subst_ren, ty_subst_id, ty_subst_contractible, ty_subst_hfiber in Gs.
  unfold ty_subst1 at 1 in Hs; cbn [ty_subst] in Hs.
  rewrite ty_subst_ren, ty_subst_id, ty_subst_contractible, ty_subst_hfiber in Hs.
  pose proof (glued_T_app _ _ _ _ _ _ Gs Gv (T_app _ _ _ _ _ _ Hs Hv)) as G.
  unfold ty_subst1 in G; rewrite ty_subst_contractible, ty_subst_hfiber in G.
  cbn [tm_subst] in G.
  rewrite !ty_subst_comp, !ty_subst_ren in G; cbn in G.
  rewrite tm_subst_ren, tm_subst_id in G; rewrite !ty_subst_id in G; exact G.
Qed.

(** * Weak glue *)

(** Close an inclusion of cofibration contexts as their order. *)
Ltac cle := apply cof_le_incl; intros ? ?; simpl in *; tauto.

(** [wglue (α ↦ h) (b) (β ↦ g)] is glued in the Glue type when [h], [b]
    and [g] are glued and the rule of [com] holds at the constant line
    of [B]. *)
Lemma glued_wglue phi Gamma a T f B h b c g :
  wf_ty phi Gamma (TGlue a T f B) ->
  has_ty (a :: phi) Gamma h (hfiber T B (equiv_fun f) b) ->
  has_ty phi Gamma b B ->
  has_ty (c :: phi) Gamma g (TGlue a T f B) ->
  tm_eq (c :: phi) Gamma (unglue a f g) b B ->
  tm_eq (c :: a :: phi) Gamma h (glue_to_fiber a f g) (hfiber T B (equiv_fun f) b) ->
  glued_has_ty (a :: phi) Gamma f (equiv T B) ->
  glued_has_ty (a :: phi) Gamma h (hfiber T B (equiv_fun f) b) ->
  glued_has_ty phi Gamma b B -> glued_has_ty (c :: phi) Gamma g (TGlue a T f B) ->
  glued_com_rule phi Gamma (ty_dshift B) ->
  glued_has_ty phi Gamma (wglue a f B h b c g) (TGlue a T f B).
Proof.
  intros HG Hh Hb Hg Ev Eh Gf Gh Gb Gg R.
  destruct (wf_glue_inv _ _ _ _ _ _ HG) as (HB & HT & Hf).
  pose proof (kan_ok_wglue _ _ _ _ _ _ _ _ _ _ HG Hh Hb Hg Ev Eh) as Hk.
  pose proof (has_ty_kan _ _ _ _ _ _ _ _ Hk) as Hcom.
  pose proof Hk as (HB' & Ht & _).
  destruct (split_inv _ _ _ _ _ _ _ Ht) as (Hac & HP & HU & EPU).
  assert (Hs : has_ty (a :: phi) Gamma (snd h)
    (TPath (ty_dshift B) (app (equiv_fun f) (fst h)) b))
    by (rewrite <- hfiber_path_ty; exact (T_snd _ _ _ _ _ Hh)).
  assert (Gs : glued_has_ty (a :: phi) Gamma (snd h)
    (TPath (ty_dshift B) (app (equiv_fun f) (fst h)) b)).
  { rewrite <- hfiber_path_ty in Hs |- *; exact (glued_T_snd _ _ _ _ _ Gh Hs). }
  assert (Gu : glued_has_ty (c :: phi) Gamma (unglue a f g) B).
  { apply (glued_T_unglue _ _ _ T); [eapply has_ty_incl; [exact Hf | inc] | exact Hg | | exact Gg].
    eapply glued_has_ty_cof_le; [exact Gf | cle]. }
  assert (Gt : glued_has_ty (cshift (cor a c) :: cshift_ctx phi) (dshift_ctx Gamma)
    (tsplit (cshift a) (papp (tm_dshift (snd h)) (dvar 0)) (cshift c)
       (tm_dshift (unglue a f g))) (ty_dshift B)).
  { apply glued_T_split; [exact Hac | eapply wf_ty_incl; [exact HB' | inc] | exact HP | exact HU | exact EPU | |].
    - eapply glued_has_ty_cof_le; [exact (glued_papp_shift _ _ _ _ _ _ Hs Gs) | cle].
    - eapply glued_has_ty_cof_le; [exact (glued_has_ty_dsubst dshift _ _ _ _ Gu) | cle]. }
  rewrite <- ty_dsubst1_shift with (r := d1) in Gb.
  pose proof (R _ _ _ _ _ Hk Gt Gb) as G; rewrite ty_dsubst1_shift in G.
  rewrite ty_dsubst1_shift in Hcom.
  unfold wglue, hcom; apply glued_T_glue;
    [exact HG | exact Hcom | exact (T_fst _ _ _ _ _ Hh) |
     exact (wglue_fun_eq _ _ _ _ _ _ _ _ _ _ HG Hh Hb Hg Ev Eh) | | exact G].
  exact (glued_T_fst _ _ _ _ _ Gh (T_fst _ _ _ _ _ Hh)).
Qed.
