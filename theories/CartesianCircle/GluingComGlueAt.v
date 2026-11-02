(** C3's aligned composition at a Glue line ([com_glue], ComGlue.v) at
    one environment, toward the Kan property of the gluing relation at
    Glue lines (GluingComAtLine.v's [glued_com_at] at [TGlue]):
    [com_glue] is the incoherent composition ([icom_glue]) whose tube
    is widened by [T]'s filler where [∀z.α] holds. Its tube is glued at
    the stages where [c ∨ ∀z.α] holds ([rglued_com_glue_tube_at]): where
    [c] holds by the tube's own, elsewhere by GluingComAtFill.v's
    [glued_fill_at] at the composition restaged there, a composition at
    [T] (GluingGluePartAt.v); so [com_glue] is glued to its value by
    GluingIcomAt.v's [glued_icom_glue_eval] ([glued_com_glue_eval_at]).
    Part (l4c3b) of docs/plans/c3-plainness.md.

    Source: Written here, following C3's GluingComGlue.v, whose
    [glued_com_glue] proves this in the glued judgments, here at the
    level of values, for the Kan operation of Glue types of Angiuli,
    Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax and
    models of Cartesian cubical type theory, Mathematical Structures in
    Computer Science 31, 2021, published version, §2.11 (pp. 448–449).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingGluePartAt,
    CartesianCircle.GluingComAtFill, CartesianCircle.ComGlueTyping,
    CartesianCircle.Induction, CartesianInterval.Decision,
    CartesianInterval.NormalEquiv, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision NormalEquiv.
From Loquat.CartesianCircle Require Export GluingGluePartAt.
From Loquat.CartesianCircle Require Import GluingComAtFill ComGlueTyping Induction.
Import ListNotations.

(** * The tube of [com_glue] *)

(** The tube of [com_glue]: where [c] holds, the tube; where [∀z.α]
    holds, [T]'s filler, glued by the Kan property at the filler's line
    of the composition restaged there. *)
Lemma rglued_com_glue_tube_at c0 s1 s2 Delta T' f' B' a T f B rho delta r r' c t b Tt Bb :
  glued_com_at (ty_dsubst (dup dshift) T) ->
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
  forall m tau, entails [] (csubst tau (cshift (csubst delta (cor c (call a))))) ->
  rglued (SGlue c0 s1 s2) (dctx tau (dshift_ctx Delta))
    (ty_dsubst tau (TGlue (csubst (dup delta) a) T' f' B'))
    (tm_dsubst tau (tsplit (cshift (csubst delta c)) t (cshift (call (csubst (dup delta) a)))
       (fill T' (dsubst delta r) (csubst delta c) t b)))
    (eval m (tsplit (cshift c) Tt (cshift (call a)) (fill T r c Tt Bb)) (venv dshift rho) (dup delta) tau).
Proof.
  intros HT Hs1 Hs1c Hs2 Rr GL HK Ht Hb m tau Hd.
  pose proof (kan_ok_com_glue _ _ _ _ _ _ _ _ _ _ _ HK) as (_ & Hg & _).
  pose proof (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ Hg tau) as Hgs.
  cbn [map] in Hgs; pose proof (has_ty_cut _ _ _ _ Hgs Hd) as Hg0.
  assert (Hss : shape_skel (SGlue c0 s1 s2) =
    shape_skel (shape_of (ty_dsubst tau (TGlue (csubst (dup delta) a) T' f' B'))))
    by (rewrite shape_skel_of_dsubst; cbn [shape_of shape_skel]; rewrite <- Hs1, <- Hs2; reflexivity).
  destruct m as [| m]; [exact (rglued_bot _ _ _ _ (eq_sym Hss) Hg0) |].
  change (eval (S m) (tsplit (cshift c) Tt (cshift (call a)) (fill T r c Tt Bb)) (venv dshift rho) (dup delta) tau)
    with (if decide [] (csubst (dcomp tau (dup delta)) (cshift c)) then eval m Tt (venv dshift rho) (dup delta) tau
          else eval m (fill T r c Tt Bb) (venv dshift rho) (dup delta) tau).
  replace (csubst (dcomp tau (dup delta)) (cshift c)) with (csubst tau (cshift (csubst delta c)))
    by (unfold cshift; rewrite !csubst_comp; apply csubst_ext; intros i; unfold dcomp; deq).
  cbn [tm_dsubst] in Hg0 |- *.
  destruct (decide [] (csubst tau (cshift (csubst delta c)))) eqn:Ec.
  - (* where [c] holds, the tube *)
    exact (rglued_split_l _ _ _ _ _ _ _ _ Hss Hg0 (decide_sound _ _ Ec) (Ht m tau (decide_sound _ _ Ec))).
  - (* where [∀z.α] holds, [T]'s filler *)
    change (csubst tau (cshift (csubst delta (cor c (call a))))) with
      (cor (csubst tau (cshift (csubst delta c))) (csubst tau (cshift (call (csubst (dup delta) a))))) in Hd.
    destruct (entails_nil_or _ _ Hd) as [Hc | Hc];
      [rewrite (decide_complete _ _ Hc) in Ec; discriminate |].
    apply (rglued_split_r _ _ _ _ _ _ _ _ Hss Hg0 Hc).
    set (sigma := dcomp tau dshift); set (theta := dscons (tau 0) dvar).
    assert (Ha : decide [] (csubst (dcomp sigma delta) (call a)) = true).
    { apply decide_complete; refine (eq_ind _ (entails []) Hc _ _).
      change (call (csubst (dup delta) a)) with (csubst delta (call a)); unfold cshift, sigma; rewrite !csubst_comp; apply csubst_ext; intros i; unfold dcomp; deq. }
    destruct (glued_glue_part_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sigma Hs1 Hs2 Rr GL HK Ht Hb Ha)
      as (GT & K & Ht' & Hb').
    pose proof (glued_fill_at s1 (dctx sigma Delta) _ T (venv sigma rho) (dcomp sigma delta) r _ c _ _ Tt Bb
      HT Hs1c ltac:(rewrite shape_skel_of_dsubst; exact Hs1) (erel_venv _ _ _ _ Rr (seq_refl _))
      GT K Ht' Hb' m theta) as G.
    assert (Eth : forall i, dsubst theta (dup sigma i) = tau i)
      by (intros [| i]; unfold theta, sigma, dcomp; deq).
    replace (fill (ty_dsubst (dup sigma) T') (dsubst (dcomp sigma delta) r) (csubst (dcomp sigma delta) c)
      (tm_dsubst (dup sigma) t) (tm_dsubst sigma b))
      with (tm_dsubst (dup sigma) (fill T' (dsubst delta r) (csubst delta c) t b)) in G
      by (rewrite tm_dsubst_fill, dsubst_comp, csubst_comp; reflexivity).
    rewrite tm_dsubst_comp, ty_dsubst_comp in G.
    assert (G' : rglued s1 (dctx tau (dshift_ctx Delta)) (ty_dsubst tau T')
      (tm_dsubst tau (fill T' (dsubst delta r) (csubst delta c) t b))
      (eval m (fill T r c Tt Bb) (venv dshift rho) (dup delta) tau)).
    { refine (rglued_eqs _ _ _ _ _ _ _ _ _ G _ (ty_dsubst_ext _ _ _ Eth) (tm_dsubst_ext _ _ _ Eth) _).
      - rewrite <- (dctx_dshift (dctx sigma Delta)), <- (dctx_dshift Delta), !dctx_comp.
        apply dctx_ext; intros i; unfold theta, sigma, dcomp; deq.
      - apply rrel_req.
        assert (Hs : seq tau (dcomp theta (dup sigma))) by (intros i; symmetry; apply Eth).
        eapply rrel_trans; [exact (proj1 (EvalStageExt.eval_vrel m) _ _ _ _ _
          (erel_venv _ _ _ _ Rr (seq_refl _)) (seq_refl _) _ _ Hs) |].
        apply eval_restage; [apply erel_venv; [exact Rr | apply seq_refl]
          | apply erel_venv2; [exact Rr | intros i; unfold sigma, dcomp; deq]
          | intros [| i]; unfold sigma, dcomp; deq]. }
    (* in the Glue type by its face rule *)
    pose proof (has_ty_wf_ty _ _ _ _ Hg0) as Hw; cbn [ty_dsubst] in Hw, Hss |- *.
    refine (rglued_conv _ _ _ _ _ _ _ _ _ G' _);
      [rewrite shape_skel_of_dsubst; exact Hs1 | exact Hss |].
    apply TE_sym, TE_glue_face; [exact Hw |].
    exact (entails_cut _ _ _ Hc (entails_subst _ _ (entails_all_shift _ []) tau)).
Qed.

(** * The aligned composition *)

(** [com_glue] glued to its value at a Glue line whose cofibration is
    the code's under the stage, where the Kan property holds at every
    substitution of dimensions in [T] and in [B]. *)
Lemma glued_com_glue_eval_at c0 s1 s2 Delta T' f' B' a T f B rho delta r r' c t b Tt Bb :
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
    (com_glue (csubst (dup delta) a) T' f' B' (dsubst delta r) (dsubst delta r') (csubst delta c) t b)
    (eval n (com_glue a T f B r r' c Tt Bb) rho delta).
Proof.
  intros HT HB Hs1 Hs1c Hs2 Hs2c Rr GL HK Ht Hb n.
  exact (glued_icom_glue_eval c0 s1 s2 Delta T' f' B' a T f B rho delta r r' (cor c (call a)) _ b _ Bb
    HT HB Hs1 Hs1c Hs2 Hs2c Rr GL (kan_ok_com_glue _ _ _ _ _ _ _ _ _ _ _ HK)
    (rglued_com_glue_tube_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (HT (dup dshift)) Hs1 Hs1c Hs2 Rr GL HK
      Ht Hb) Hb n).
Qed.
