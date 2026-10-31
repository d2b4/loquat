(** The filler of a composition in C3's gluing relation at one
    environment: the tube of a composition glued at the filler's line,
    and the filler at a line where the Kan property
    (GluingComAtLine.v's [glued_com_at]) holds at the filler's line,
    glued to its value. Moved out of GluingComAtSigma.v, which uses it
    for the first projection of a Σ composition, as GluingComAtCoe.v
    does for the coercion's filler. Part (d6d4b3c2) of C3's Dec
    (docs/plans/c3-dec.md).

    Source: Written here, following C3's GluingComSigma.v, whose
    [glued_com_sigma] glues the filler of the first projection in the
    glued judgments, here at the level of values, for the filler of
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
    Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version, §2.8
    (Σ types and their Kan operation, p. 445).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingComAtLine, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export GluingComAtLine.
Import ListNotations.

(** * The filler *)

(** The tube of a composition, glued at the filler's line. *)
Lemma tube_fill s Delta A' C t T rho delta :
  erel rho rho ->
  (forall m tau, entails [] (csubst tau (cshift C)) ->
     rglued s (dctx tau (dshift_ctx Delta)) (ty_dsubst tau A') (tm_dsubst tau t)
       (eval m T (venv dshift rho) (dup delta) tau)) ->
  forall m tau, entails [] (csubst tau (cshift (cshift C))) ->
  rglued s (dctx tau (dshift_ctx (dshift_ctx Delta))) (ty_dsubst tau (ty_dsubst (dup dshift) A'))
    (tm_dsubst tau (tm_dsubst (dup dshift) t))
    (eval m (tm_dsubst (dup dshift) T) (venv dshift (venv dshift rho)) (dup (dup delta)) tau).
Proof.
  intros Rr Ht m tau Hc.
  assert (Hc1 : entails [] (csubst (dcomp tau (dup dshift)) (cshift C))).
  { replace (csubst (dcomp tau (dup dshift)) (cshift C)) with (csubst tau (cshift (cshift C))); [exact Hc |].
    unfold cshift; rewrite !csubst_comp; apply csubst_ext; intros i; deq. }
  set (E := venv dshift (venv dshift rho)); set (D := dup (dup delta)).
  assert (RE : erel (venv (dup dshift) (venv dshift rho)) E)
    by (apply erel_venv2; [exact Rr | intros i; reflexivity]).
  assert (HD : seq (dcomp D (dup dshift)) (dcomp (dup dshift) (dup delta))) by (intros [| i]; unfold D, dcomp; deq).
  pose proof (Ht m _ Hc1) as Gt.
  refine (rglued_eqs _ _ _ _ _ _ _ _ _ (proj2 (rglued_sim _ _ _ _ _ _ (eval_dsubst_sim m T (dup dshift) E D tau)) _) _ _ _ (req_refl _)).
  - refine (rglued_req _ _ _ _ _ _ (rrel_req _ _ _) Gt).
    apply rrel_sym, eval_restage;
      [apply erel_venv; [exact Rr | apply seq_refl] | exact RE | intros i; symmetry; apply HD].
  - rewrite <- (dctx_dshift Delta), <- (dctx_dshift (dctx dshift Delta)), !dctx_comp;
      apply dctx_ext; intros i; deq.
  - rewrite ty_dsubst_comp; reflexivity.
  - rewrite tm_dsubst_comp; reflexivity.
Qed.

(** The filler of a composition at a line where the Kan property holds
    at the filler's line. *)
Lemma glued_fill_at s1 Delta A1' A1 rho delta r R' c t b T B :
  glued_com_at (ty_dsubst (dup dshift) A1) ->
  shape_skel s1 = shape_skel (shape_of A1) -> shape_skel s1 = shape_skel (shape_of A1') -> erel rho rho ->
  glued_ty s1 (dshift_ctx Delta) A1' A1 (venv dshift rho) (dup delta) ->
  kan_ok [] Delta A1' (dsubst delta r) R' (csubst delta c) t b ->
  (forall m tau, entails [] (csubst tau (cshift (csubst delta c))) ->
     rglued s1 (dctx tau (dshift_ctx Delta)) (ty_dsubst tau A1') (tm_dsubst tau t)
       (eval m T (venv dshift rho) (dup delta) tau)) ->
  (forall m, glued s1 Delta (ty_dsubst1 (dsubst delta r) A1') b (eval m B rho delta)) ->
  forall m, glued s1 (dshift_ctx Delta) A1' (fill A1' (dsubst delta r) (csubst delta c) t b)
    (eval m (fill A1 r c T B) (venv dshift rho) (dup delta)).
Proof.
  intros IH Hs Hs' Rr GL HK Ht Hb m.
  assert (E1 : forall q, dsubst (dup delta) (dshift_dim q) = dshift_dim (dsubst delta q))
    by (intros q; unfold dshift_dim; rewrite !dsubst_comp; apply dsubst_ext; intros; reflexivity).
  assert (E2 : csubst (dup delta) (cshift c) = cshift (csubst delta c))
    by (unfold cshift; rewrite !csubst_comp; apply csubst_ext; intros; reflexivity).
  pose proof (IH s1 (dshift_ctx Delta) (ty_dsubst (dup dshift) A1') (venv dshift rho) (dup delta) (dshift_dim r)
    (dvar 0) (cshift c) (tm_dsubst (dup dshift) t) (tm_dshift b) (tm_dsubst (dup dshift) T) (tm_dshift B) m) as G0.
  rewrite E1, E2 in G0; change (dsubst (dup delta) (dvar 0)) with (dvar 0) in G0.
  rewrite ty_dsubst1_fill in G0; apply G0; clear G0.
  - rewrite shape_skel_of_dsubst; exact Hs.
  - rewrite shape_skel_of_dsubst; exact Hs'.
  - apply erel_venv; [exact Rr | apply seq_refl].
  - pose proof (glued_ty_dsubst (dup dshift) _ _ _ _ _ _ GL) as GL2.
    apply (glued_ty_code_dsubst _ _ _ _ _ _ _ _ ltac:(intros i; reflexivity)).
    replace (dctx (dup dshift) (dshift_ctx Delta)) with (dshift_ctx (dshift_ctx Delta)) in GL2
      by (rewrite <- (dctx_dshift Delta), <- (dctx_dshift (dctx dshift Delta)), !dctx_comp;
          apply dctx_ext; intros i; deq).
    refine (glued_ty_ext _ _ _ _ _ _ _ _ GL2 _ _ _).
    + apply erel_venv; [apply erel_venv; [exact Rr | apply seq_refl] | apply seq_refl].
    + apply env_req_of_erel, erel_venv2; [exact Rr | intros i; deq].
    + intros [| i]; unfold dcomp; deq.
  - exact (kan_ok_fill _ _ _ _ _ _ _ _ HK).
  - exact (tube_fill _ _ _ _ _ _ _ _ Rr Ht).
  - intros k; pose proof (glued_eval_dsubst dshift _ _ _ _ _ _ _ _ (dup delta) k Rr
      (erel_venv _ _ _ _ Rr (seq_refl _)) ltac:(intros i; deq) (Hb k)) as Gs.
    rewrite dctx_dshift in Gs.
    replace (ty_dsubst1 (dshift_dim (dsubst delta r)) (ty_dsubst (dup dshift) A1'))
      with (ty_dsubst dshift (ty_dsubst1 (dsubst delta r) A1')); [exact Gs |].
    unfold ty_dsubst1; rewrite !ty_dsubst_comp; apply ty_dsubst_ext; intros [| i]; deq.
Qed.
