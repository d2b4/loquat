(** The tube of C3's incoherent composition ([icom_glue], ComGlue.v)
    at its target, at one environment, toward the Kan property of the
    gluing relation at Glue lines (GluingComAtLine.v's [glued_com_at]
    at [TGlue]): [tsplit] of the tube at [r'], where [c] holds, and of
    the base, where [r = r'], is glued to its value at the stages where
    [c ∨ r = r'] holds, at any line ([rglued_icom_tube_at]); and a
    term glued to its value at every fuel is glued, under a
    substitution of dimensions, to its value under the environment and
    stage it reaches ([glued_restage]). Part (l4c2b4b1) of
    docs/plans/c3-plainness.md.

    Source: Written here, following C3's GluingComGlue.v, whose
    [glued_icom_glue] glues this tube in the glued judgments, here at
    the level of values, as GluingComAtPath.v does for the tube of a
    composition at a path line, for the [icom] of Glue types of
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
    Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version, §2.11
    (p. 449).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingComAtPath,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianCircle Require Export GluingComAtPath.
Import ListNotations.

(** * The tube at the target *)

(** The tube of the incoherent composition at its target: where [c]
    holds, the tube at [r'], glued at its line's stages; where
    [r = r'], the base. *)
Lemma rglued_icom_tube_at s Delta A' rho delta r r' c t b T B :
  erel rho rho -> shape_skel s = shape_skel (shape_of A') ->
  has_ty [csubst delta (cor c (ceq r r'))] Delta
    (tsplit (csubst delta c) (tm_dsubst1 (dsubst delta r') t) (ceq (dsubst delta r) (dsubst delta r')) b)
    (ty_dsubst1 (dsubst delta r') A') ->
  (forall m tau, entails [] (csubst tau (cshift (csubst delta c))) ->
     rglued s (dctx tau (dshift_ctx Delta)) (ty_dsubst tau A') (tm_dsubst tau t)
       (eval m T (venv dshift rho) (dup delta) tau)) ->
  (forall m, glued s Delta (ty_dsubst1 (dsubst delta r) A') b (eval m B rho delta)) ->
  forall m tau, entails [] (csubst tau (csubst delta (cor c (ceq r r')))) ->
  rglued s (dctx tau Delta) (ty_dsubst tau (ty_dsubst1 (dsubst delta r') A'))
    (tm_dsubst tau (tsplit (csubst delta c) (tm_dsubst1 (dsubst delta r') t)
       (ceq (dsubst delta r) (dsubst delta r')) b))
    (eval m (tsplit c (tm_dsubst1 r' T) (ceq r r') B) rho delta tau).
Proof.
  intros Rr Hs Hg Ht Hb m tau Hd.
  pose proof (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ Hg tau) as Hgs.
  cbn [map] in Hgs; pose proof (has_ty_cut _ _ _ _ Hgs Hd) as Hg0.
  assert (Hss : shape_skel s = shape_skel (shape_of (ty_dsubst tau (ty_dsubst1 (dsubst delta r') A'))))
    by (unfold ty_dsubst1; rewrite !shape_skel_of_dsubst; exact Hs).
  destruct m as [| m]; [exact (rglued_bot _ _ _ _ (eq_sym Hss) Hg0) |].
  change (eval (S m) (tsplit c (tm_dsubst1 r' T) (ceq r r') B) rho delta tau) with
    (if decide [] (csubst (dcomp tau delta) c) then eval m (tm_dsubst1 r' T) rho delta tau
     else eval m B rho delta tau).
  replace (csubst (dcomp tau delta) c) with (csubst tau (csubst delta c))
    by (rewrite csubst_comp; reflexivity).
  cbn [tm_dsubst] in Hg0 |- *.
  destruct (decide [] (csubst tau (csubst delta c))) eqn:Ec.
  - (* where [c] holds, the tube at [r'] *)
    apply (rglued_split_l _ _ _ _ _ _ _ _ Hss Hg0 (decide_sound _ _ Ec)).
    apply (proj2 (rglued_sim _ _ _ _ _ _ (eval_dsubst_sim m T (dscons r' dvar) rho delta tau))).
    set (theta := dcomp tau (dscons (dsubst delta r') dvar)).
    assert (Hc : entails [] (csubst theta (cshift (csubst delta c)))).
    { replace (csubst theta (cshift (csubst delta c))) with (csubst tau (csubst delta c));
        [exact (decide_sound _ _ Ec) |].
      unfold theta, cshift; rewrite !csubst_comp; apply csubst_ext; intros i; unfold dcomp; deq. }
    refine (rglued_eqs _ _ _ _ _ _ _ _ _ (Ht m theta Hc) _ _ _ _).
    + unfold theta; rewrite <- dctx_dshift, !dctx_comp.
      rewrite (dctx_ext _ tau Delta); [reflexivity |]. intros i; unfold dcomp; deq.
    + unfold theta, ty_dsubst1; rewrite ty_dsubst_comp; reflexivity.
    + unfold theta, tm_dsubst1; rewrite tm_dsubst_comp; reflexivity.
    + apply rrel_req, rrel_sym; unfold theta.
      apply (eval_restage m T (venv dshift rho) (dup delta) (dscons (dsubst delta r') dvar));
        [apply erel_venv; [exact Rr | apply seq_refl] | | intros [| i]; unfold dcomp; deq].
      intros k s1 s2 Hs12.
      pose proof (erel_venv1 rho (dscons (dsubst delta r') dvar) dshift dvar Rr (fun i => eq_refl)
        k s1 s2 Hs12) as H1.
      eapply rrel_trans; [exact H1 | exact (erel_venv_id rho Rr k s2 s2 (seq_refl _))].
  - (* elsewhere [r = r'], and the base *)
    cbn [csubst] in Hd.
    destruct (entails_nil_or _ _ Hd) as [Hc | Hr];
      [rewrite (Decision.decide_complete _ _ Hc) in Ec; discriminate |].
    apply (rglued_split_r _ _ _ _ _ _ _ _ Hss Hg0 Hr).
    pose proof (entails_nil_eq _ _ Hr) as Er.
    refine (rglued_eqs _ _ _ _ _ _ _ _ _ (Hb m tau) eq_refl _ eq_refl (req_refl _)).
    unfold ty_dsubst1; rewrite !ty_dsubst_comp; apply ty_dsubst_ext; intros [| i]; unfold dcomp; cbn;
      [exact Er | reflexivity].
Qed.

(** * Restaging *)

(** A term glued to its value at every fuel is glued, under a
    substitution of dimensions, to its value under the environment and
    stage it reaches. *)
Lemma glued_restage tau s Delta T u t rho delta : erel rho rho ->
  (forall m, glued s Delta T u (eval m t rho delta)) ->
  forall m, glued s (dctx tau Delta) (ty_dsubst tau T) (tm_dsubst tau u)
    (eval m t (venv tau rho) (dcomp tau delta)).
Proof.
  intros Rr G m sigma.
  refine (rglued_req _ _ _ _ _ _ _ (glued_dsubst tau _ _ _ _ _ (G m) sigma)).
  apply rrel_req, rrel_sym, eval_restage;
    [exact Rr | apply erel_venv; [exact Rr | apply seq_refl] | apply seq_refl].
Qed.
