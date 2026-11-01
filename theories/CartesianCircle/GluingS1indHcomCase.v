(** The case of a stuck composition in the glued [s1ind] (part
    (d6d4b3d2b) of C3's Dec, docs/plans/c3-dec.md): the statement
    [s1ind_ih] that GluingS1indHcom.v proves by induction on [gs1], the
    glued [s1ind] at a term of the circle under every glued environment
    and glued branches; and at a stuck composition, the composition
    [s1ind_comt] evaluates glued to the right side of [E_s1ind_com] by
    GluingS1indLine.v's line and GluingComAtAll.v's [glued_com_at_all],
    its tube glued by the induction hypothesis at the stage
    [dscons (τ' 0) (dcomp τ' dshift)] of each stage [τ'] of the line's
    context where the cofibration holds, and its base by the induction
    hypothesis at each stage, through GluingS1indHcomParts.v.

    Source: Written here, following C3's CircleTyping.v's
    [has_ty_s1ind_com] for the composition and its types, for the
    elimination of the circle on a composition of Sterling and Angiuli,
    Normalization for Cubical Type Theory, LICS 2021, arXiv
    2101.11479v2, Fig. 11 (p. 21).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.GluingS1indHcomParts,
    CartesianCircle.GluingS1indNf, CartesianCircle.GluingS1indLine,
    CartesianCircle.GluingEnv, CartesianCircle.GluingSemantic,
    CartesianCircle.Plain, CartesianCircle.SyntaxLaws,
    CartesianCircle.EvalStageExt, CartesianCircle.S1indReadings,
    CartesianInterval.Decision, CartesianInterval.InstanceLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision InstanceLaws.
From Loquat.CartesianCircle Require Export GluingS1indHcomParts.
From Loquat.CartesianCircle Require Import GluingS1indNf GluingS1indLine GluingEnv GluingSemantic
  Plain SyntaxLaws EvalStageExt S1indReadings.
Import ListNotations.

(** * The statement *)

(** The glued [s1ind] at a term [u] of the circle whose reading at the
    identity stage is [a], under every glued environment and glued
    branches. *)
Definition s1ind_ih phi Gamma C Delta u a : Prop :=
  forall tau rho delta b0 l0 wb wl n x, glued_env phi Gamma Delta tau rho delta ->
  s1ind_branches (shape_of C) Delta (ty_subst (up tau) (ty_dsubst delta C)) b0 l0 wb wl ->
  x dvar = a -> glued SS1 Delta TS1 u x -> vrel x x ->
  rglued (shape_of C) Delta (ty_subst1 u (ty_subst (up tau) (ty_dsubst delta C)))
    (s1ind (ty_subst (up tau) (ty_dsubst delta C)) b0 l0 u) (vs1ind n C rho delta wb wl x).

(** * A stuck composition *)

Section Hcom.

Variables (phi : list cof) (Gamma : list ty) (C : ty) (Delta : list ty) (tau : nat -> tm)
  (rho : nat -> val) (delta : stage) (b0 l0 : tm) (wb wl : val) (r r' : dim) (c : cof)
  (t b : tm) (tv bv : val).

Local Notation C' := (ty_subst (up tau) (ty_dsubst delta C)).
Local Notation Cr := (ty_ren (up_ren (fun k => 4 + k)) (ty_dsubst delta C)).
Local Notation E := (econs bv (econs (vtube tv) (econs wb (econs wl rho)))).
Local Notation L := (ty_subst1 (fill TS1 r c t b) (ty_dshift C')).

Hypotheses (GC : glued_wf_ty phi (TS1 :: Gamma) C) (Hfree : gfree C)
  (Hg : glued_env phi Gamma Delta tau rho delta)
  (HB : s1ind_branches (shape_of C) Delta C' b0 l0 wb wl)
  (Hcom : has_ty [] Delta (com TS1 r r' c t b) TS1) (Rt : vrel tv tv) (Rb : vrel bv bv)
  (Ht : forall theta, decide [] (csubst theta (cshift c)) = true ->
     gs1 (dctx theta (dshift_ctx Delta)) (tm_dsubst theta t) (tv theta))
  (Hb : forall sigma, gs1 (dctx sigma Delta) (tm_dsubst sigma b) (bv sigma)).

(** The environment of [s1ind_comt] is regular. *)
Lemma erel_s1ind_comt : erel E E.
Proof.
  pose proof HB as (_ & _ & _ & _ & _ & Rwb & _ & Rwl).
  apply erel_econs; [exact Rb | apply erel_econs; [apply vrel_tube, Rt |
    apply erel_econs; [exact Rwb | apply erel_econs; [exact Rwl | exact (proj1 (proj2 (proj2 Hg)))]]]].
Qed.

(** The composition [s1ind_comt] evaluates is glued to the right side
    of [E_s1ind_com], when its tube and its base are. *)
Lemma rglued_s1ind_comt m :
  (forall m' tau', entails [] (csubst tau' (cshift c)) ->
     rglued (shape_of C) (dctx tau' (dshift_ctx Delta)) (ty_dsubst tau' L)
       (tm_dsubst tau' (s1ind (ty_dshift C') (tm_dshift b0) (tm_dsubst (dup dshift) l0) t))
       (eval m' (s1ind (ty_dshift Cr) (tm_dshift (var 2)) (tm_dsubst (dup dshift) (papp (var 3) (dvar 0)))
          (papp (var 1) (dvar 0))) (venv dshift E) (dup dvar) tau')) ->
  (forall m', glued (shape_of C) Delta (ty_dsubst1 r L) (s1ind C' b0 l0 b)
     (eval m' (s1ind Cr (var 2) (papp (var 3) (dvar 0)) (var 0)) E dvar)) ->
  rglued (shape_of C) Delta (ty_subst1 (com TS1 r r' c t b) C')
    (s1ind C' b0 l0 (com TS1 r r' c t b)) (eval m (s1ind_comt (ty_dsubst delta C) r r' c) E dvar dvar).
Proof.
  intros HT HBa.
  pose proof (com_inv _ _ _ _ _ _ _ _ _ Hcom) as HK.
  pose proof HB as (Hb0 & Hl & Hl0 & Hl1 & _ & Rwb & _ & Rwl).
  pose proof (glued_ty_s1ind_line phi Gamma C Delta tau rho delta r r' c t b tv bv wb wl
    GC Hg HK Rt Rb Rwb Rwl Ht Hb) as GL.
  rewrite motive_dshift_subst1 in GL.
  assert (HfA : gfree (ty_subst1 (fill TS1 r c (papp (var 1) (dvar 0)) (var 0)) (ty_dshift Cr)))
    by (unfold ty_subst1, ty_dshift; rewrite gfree_subst, gfree_dsubst, gfree_ren, gfree_dsubst;
        exact Hfree).
  pose proof (glued_com_at_all _ HfA (shape_of C) Delta L E dvar r r' c) as GCA.
  rewrite !dsubst_id, !csubst_id in GCA.
  pose proof (glued_ty_line_wf _ _ _ _ _ _ (GC _ _ _ _ (glued_env_motive_s1 _ _ _ _ _ _ Hg))) as HC.
  pose proof (T_s1ind _ _ _ _ _ _ HC Hb0 Hl Hl0 Hl1 Hcom) as Hty.
  pose proof erel_s1ind_comt as RE.
  assert (HsL : shape_skel (shape_of C) = shape_skel (shape_of L))
    by (unfold ty_dshift; rewrite shape_of_subst1, shape_skel_of_dsubst, shape_of_subst, shape_skel_of_dsubst;
        reflexivity).
  assert (HsA : shape_skel (shape_of C)
    = shape_skel (shape_of (ty_subst1 (fill TS1 r c (papp (var 1) (dvar 0)) (var 0)) (ty_dshift Cr))))
    by (unfold ty_dshift; rewrite shape_of_subst1, shape_skel_of_dsubst, shape_of_ren, shape_skel_of_dsubst;
        reflexivity).
  pose proof (GCA _ _ _ _ m HsA HsL RE GL (kan_ok_s1ind_com _ _ _ _ _ _ _ _ _ _ Hty) HT HBa dvar) as G0.
  rewrite dctx_id, ty_dsubst_id, tm_dsubst_id, s1ind_comt_end_ty in G0.
  assert (Hs0 : shape_skel (shape_of C) = shape_skel (shape_of (ty_subst1 (com TS1 r r' c t b) C')))
    by (rewrite shape_of_subst1, shape_of_subst, shape_skel_of_dsubst; reflexivity).
  exact (rglued_tm_eq _ _ _ _ _ _ Hs0 G0 (E_sym _ _ _ _ _ (E_s1ind_com _ _ _ _ _ _ _ _ _ _ Hty)) Hty).
Qed.

(** The tube: at each stage of the line's context where the
    cofibration holds, the induction hypothesis at the tube's reading
    there glues the tube's [s1ind] to its reading. *)
Lemma rglued_s1ind_comt_tube_ih m' tau' :
  (forall theta, decide [] (csubst theta (cshift c)) = true ->
     s1ind_ih phi Gamma C (dctx theta (dshift_ctx Delta)) (tm_dsubst theta t) (tv theta)) ->
  entails [] (csubst tau' (cshift c)) ->
  rglued (shape_of C) (dctx tau' (dshift_ctx Delta)) (ty_dsubst tau' L)
    (tm_dsubst tau' (s1ind (ty_dshift C') (tm_dshift b0) (tm_dsubst (dup dshift) l0) t))
    (eval m' (s1ind (ty_dshift Cr) (tm_dshift (var 2)) (tm_dsubst (dup dshift) (papp (var 3) (dvar 0)))
       (papp (var 1) (dvar 0))) (venv dshift E) (dup dvar) tau').
Proof.
  intros IH Hc.
  pose proof (com_inv _ _ _ _ _ _ _ _ _ Hcom) as HK.
  pose proof (glued_ty_line_wf _ _ _ _ _ _ (GC _ _ _ _ (glued_env_motive_s1 _ _ _ _ _ _ Hg))) as HC.
  apply rglued_s1ind_comt_tube.
  (* The tube's reading at the identity stage is its reading at [θ],
     which agrees with [τ'] pointwise. *)
  set (theta := dscons (dcomp dvar tau' 0) (dcomp (dcomp dvar tau') dshift)).
  assert (Eth : forall k, theta k = tau' k)
    by (intros [| k]; cbn; unfold dcomp; rewrite ?dsubst_id; reflexivity).
  assert (Hdec : decide [] (csubst theta (cshift c)) = true)
    by (apply decide_complete; rewrite (csubst_ext theta tau') by exact Eth; exact Hc).
  pose proof (IH theta Hdec) as IH'; clear IH.
  rewrite (dctx_ext theta tau'), (tm_dsubst_ext _ theta tau') in IH' by exact Eth.
  set (tau0 := fun n => tm_dsubst tau' (tm_dsubst dshift (tau n))).
  assert (EM : ty_dsubst tau' (ty_dshift C')
    = ty_subst (up tau0) (ty_dsubst (dcomp tau' (dcomp dshift delta)) C)).
  { unfold ty_dshift; rewrite (ty_dsubst_subst_up dshift tau delta (dcomp dshift delta) C (seq_refl _)).
    rewrite (ty_dsubst_subst_up tau' _ (dcomp dshift delta) _ C (seq_refl _)); reflexivity. }
  assert (Hsk : forall u, shape_skel (shape_of C)
    = shape_skel (shape_of (ty_dsubst tau' (ty_subst1 u (ty_dshift C')))))
    by (intros u; unfold ty_dshift; rewrite shape_skel_of_dsubst, shape_of_subst1, shape_skel_of_dsubst,
          shape_of_subst, shape_skel_of_dsubst; reflexivity).
  refine (rglued_conv _ _ _ _ _ _ _ (Hsk _) (Hsk _) _ (s1ind_tube_ty_eq _ _ _ _ _ _ _ _ HC HK Hc)).
  rewrite ty_dsubst_subst1; cbn [tm_dsubst]; rewrite EM.
  unfold s1ind_ih in IH'; apply IH'; clear IH'.
  - exact (glued_env_dsubst tau' _ _ _ _ _ _ (glued_env_dsubst dshift _ _ _ _ _ _ Hg)).
  - rewrite <- EM; apply s1ind_branches_dsubst.
    apply (s1ind_branches_eta _ _ _ _ _ _ (vshift dshift wl)); [reflexivity | |].
    + exact (erel_venv _ _ _ _ erel_s1ind_comt (seq_refl _)).
    + exact (s1ind_branches_dsubst dshift _ _ _ _ _ _ _ HB).
  - reflexivity.
  - exact (glued_tube_path _ _ _ _ _ Ht Hc).
  - apply vrel_shift; [apply vrel_tube_path, Rt | apply seq_refl].
Qed.

(** The base: at each stage, the induction hypothesis at the base's
    reading there glues the base's [s1ind] to its reading. *)
Lemma glued_s1ind_comt_base_ih m' :
  (forall sigma, s1ind_ih phi Gamma C (dctx sigma Delta) (tm_dsubst sigma b) (bv sigma)) ->
  glued (shape_of C) Delta (ty_dsubst1 r L) (s1ind C' b0 l0 b)
    (eval m' (s1ind Cr (var 2) (papp (var 3) (dvar 0)) (var 0)) E dvar).
Proof.
  intros IH sigma.
  pose proof (com_inv _ _ _ _ _ _ _ _ _ Hcom) as HK.
  pose proof (glued_ty_line_wf _ _ _ _ _ _ (GC _ _ _ _ (glued_env_motive_s1 _ _ _ _ _ _ Hg))) as HC.
  apply rglued_s1ind_comt_base.
  (* The base's reading at the identity stage is its reading at [θ],
     which agrees with [σ] pointwise. *)
  set (theta := dcomp dvar sigma).
  assert (Eth : forall k, theta k = sigma k) by (intros k; unfold theta, dcomp; apply dsubst_id).
  pose proof (IH theta) as IH'; clear IH.
  rewrite (dctx_ext theta sigma), (tm_dsubst_ext _ theta sigma) in IH' by exact Eth.
  set (tau0 := fun n => tm_dsubst sigma (tau n)).
  assert (EM : ty_dsubst sigma C' = ty_subst (up tau0) (ty_dsubst (dcomp sigma delta) C))
    by exact (ty_dsubst_subst_up sigma tau delta _ C (seq_refl _)).
  pose proof (proj1 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _
    (s1ind_base_ty_eq _ _ _ _ _ _ _ HC HK) sigma) as HE; cbn [map] in HE.
  refine (rglued_conv (shape_of C) (shape_of C) _ _ _ _ _ _ _ _ HE).
  { rewrite shape_skel_of_dsubst, shape_of_subst1, shape_of_subst, shape_skel_of_dsubst; reflexivity. }
  { unfold ty_dsubst1, ty_dshift; rewrite shape_skel_of_dsubst, shape_skel_of_dsubst, shape_of_subst1,
      shape_skel_of_dsubst, shape_of_subst, shape_skel_of_dsubst; reflexivity. }
  rewrite ty_dsubst_subst1; cbn [tm_dsubst]; rewrite EM.
  unfold s1ind_ih in IH'; apply IH'; clear IH'.
  - exact (glued_env_dsubst sigma _ _ _ _ _ _ Hg).
  - rewrite <- EM; apply s1ind_branches_dsubst.
    apply (s1ind_branches_eta _ _ _ _ _ _ wl); [reflexivity | exact erel_s1ind_comt | exact HB].
  - reflexivity.
  - intros sigma'; unfold vshift; rewrite dctx_comp, tm_dsubst_comp.
    pose proof (Hb (dcomp sigma' sigma)) as G; split; [exact (gs1_typed _ _ _ G) | exact G].
  - exact (vrel_shift _ _ _ _ Rb (seq_refl _)).
Qed.

End Hcom.
