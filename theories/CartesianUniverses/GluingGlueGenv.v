(** A Glue type's parts at a glued substitution, for C4's semantic rules
    (GluingSemantic.v): [gglue_given_genv] gives GluingGlueAt.v's [gglue_given] at
    the substitution's closure, the term naming the equivalence glued by its
    semantic judgment and its relation to its computation coming from its typing
    ([genv_tm_tie]); and [gglue_setup] is what every rule of a Glue type reads of
    its parts' judgments. Part (n4d6c) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingGlue.v (CartesianCircle).
    Departures: levels stand where C3 has shapes, and the parts are relations
    over stages, by the decision of 2026-11-05 in docs/process/decisions.md on
    how gluing supplies a type's reading.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export GluingGlueAt.
From Loquat.CartesianUniverses Require Import Presupposition.
Import ListNotations.

(** * The parts at a glued substitution *)

Section Parts.
  Variables (phi : list cof) (Gamma : list ty) (a : cof) (T : ty) (f : tm) (B : ty) (l : nat).
  Hypothesis Tf : has_ty (a :: phi) Gamma f (equiv T B).
  Hypothesis IT : forall Delta tau rho delta, genv (a :: phi) Gamma Delta tau rho delta ->
    gty l T rho delta Delta (ty_subst tau (ty_dsubst delta T)).
  Hypothesis IE : forall Delta tau rho delta, genv (a :: phi) Gamma Delta tau rho delta ->
    gty l (equiv T B) rho delta Delta (ty_subst tau (ty_dsubst delta (equiv T B))).
  Hypothesis IF : forall Delta tau rho delta, genv (a :: phi) Gamma Delta tau rho delta ->
    exists k, gl k (equiv T B) rho delta Delta (ty_subst tau (ty_dsubst delta (equiv T B)))
      (tm_subst tau (tm_dsubst delta f)) (ceval f rho delta).
  Variables (Delta : list ty) (tau : nat -> tm) (rho : cenv) (delta : stage).
  Hypothesis Hg : genv phi Gamma Delta tau rho delta.

  Let T' := ty_subst tau (ty_dsubst delta T).
  Let f' := tm_subst tau (tm_dsubst delta f).
  Let B' := ty_subst tau (ty_dsubst delta B).

  Let Gr : cereg rho := proj1 (proj2 (proj2 (proj2 Hg))).
  Let Gs s : cereg (cenv_shift s rho) := cereg_shift s _ Gr.
  Let Gi s : cereg (cenv_ren (fun k => k) (cenv_shift s rho)) := cereg_ren _ _ (Gs s).

  (** The substitution at a later stage where the cofibration holds. *)
  Lemma genv_on s : decide [] (csubst (dcomp s delta) a) = true ->
    genv (a :: phi) Gamma (dctx s Delta) (fun n => tm_ren (fun k => k) (tm_dsubst s (tau n)))
      (cenv_ren (fun k => k) (cenv_shift s rho)) (dcomp s delta).
  Proof.
    intros Hd; exact (genv_cof _ _ _ _ _ _ _ (genv_stage s _ _ _ _ _ _ Hg) Hd).
  Qed.

  (** The term naming the equivalence is in the model at such a stage. *)
  Lemma gglue_on_cper s : decide [] (csubst (dcomp s delta) a) = true ->
    cper (equiv T B) (cenv_shift s rho) (dcomp s delta) (ceval f (cenv_shift s rho) (dcomp s delta))
      (ceval f (cenv_shift s rho) (dcomp s delta)).
  Proof.
    intros Hd.
    pose proof (creg_eval f _ (dcomp s delta) (Gs s)) as Rc.
    pose proof (comp_eq_eval f _ _ (dcomp s delta) _ (ceenv_ren_id (cenv_shift s rho)) (seq_refl _)) as Ec.
    pose proof (genv_tm_cper _ _ _ _ _ _ _ _ Tf (genv_on s Hd)) as Pc.
    pose proof (cper_eenv _ _ _ _ _ _ _ (Gi s) (Gs s) (ceenv_ren_id _) (seq_refl _) Pc) as Pc1.
    exact (cper_ccof _ _ _ _ _ _ _ (Gs s) Rc Rc (ccof_comp_eq _ _ Ec) (ccof_comp_eq _ _ Ec) Pc1).
  Qed.

  (** The parts at the substitution's closure. *)
  Lemma gglue_given_genv : gglue_given l a T f B rho delta Delta T' f' B'.
  Proof.
    assert (Ei : ty_subst tau (ty_dsubst delta (equiv T B)) = equiv T' B')
      by (rewrite ty_dsubst_equiv, ty_subst_equiv; reflexivity).
    constructor; intros s Hd; pose proof (genv_on s Hd) as Hg1;
      pose proof (creg_eval f _ (dcomp s delta) (Gs s)) as Rc;
      pose proof (comp_eq_eval f _ _ (dcomp s delta) _ (ceenv_ren_id (cenv_shift s rho)) (seq_refl _)) as Ec.
    - pose proof (IT _ _ _ _ Hg1) as H; rewrite <- ty_later, ty_ren_id in H.
      exact (gty_ext _ _ _ _ _ _ _ _ (Gi s) (Gs s) (ceenv_ren_id _) (seq_refl _) H).
    - pose proof (IE _ _ _ _ Hg1) as H; rewrite <- ty_later, ty_ren_id, Ei in H.
      exact (gty_ext _ _ _ _ _ _ _ _ (Gi s) (Gs s) (ceenv_ren_id _) (seq_refl _) H).
    - destruct (IF _ _ _ _ Hg1) as (k & G).
      rewrite <- ty_later, <- tm_later, ty_ren_id, tm_ren_id, Ei in G.
      exists k; exact (gl_ext _ _ _ _ _ _ _ _ _ _ _ (Gi s) (Gs s) (ceenv_ren_id _) (seq_refl _) Rc Ec G).
    - pose proof (genv_tm_tie _ _ _ _ _ _ _ _ Tf Hg1) as Hy.
      rewrite <- ty_later, <- tm_later, ty_ren_id, tm_ren_id, Ei in Hy.
      exact (gtie_ext _ _ _ _ _ Rc Ec Hy).
    - exact (gglue_on_cper s Hd).
    - pose proof (genv_ty_rel _ _ _ _ _ _ _ (has_ty_wf_ty _ _ _ _ Tf) Hg1) as Hr.
      rewrite <- ty_later, ty_ren_id, Ei in Hr.
      exact (gty_rel_eenv _ _ _ _ _ _ _ (Gi s) (Gs s) (ceenv_ren_id _) (seq_refl _) Hr).
  Qed.
End Parts.

(** What every rule of a Glue type reads of its parts' judgments: the
    equivalence's typing and its instance, and the parts
    at any level above one. *)
Lemma gglue_setup phi Gamma a T f B : wf_ty phi Gamma (TGlue a T f B) ->
  gsem_ty phi Gamma B -> gsem_ty (a :: phi) Gamma T -> gsem_tm (a :: phi) Gamma f (equiv T B) ->
  has_ty (a :: phi) Gamma f (equiv T B) /\
  (forall Delta tau rho delta, genv (a :: phi) Gamma Delta tau rho delta ->
     exists k, gl k (equiv T B) rho delta Delta (ty_subst tau (ty_dsubst delta (equiv T B)))
       (tm_subst tau (tm_dsubst delta f)) (ceval f rho delta)) /\
  exists l0, forall l, l0 <= l ->
    (forall Delta tau rho delta, genv phi Gamma Delta tau rho delta ->
       gty l B rho delta Delta (ty_subst tau (ty_dsubst delta B))) /\
    (forall Delta tau rho delta, genv (a :: phi) Gamma Delta tau rho delta ->
       gty l T rho delta Delta (ty_subst tau (ty_dsubst delta T))) /\
    (forall Delta tau rho delta, genv (a :: phi) Gamma Delta tau rho delta ->
       gty l (equiv T B) rho delta Delta (ty_subst tau (ty_dsubst delta (equiv T B)))).
Proof.
  intros HT IB IT If.
  destruct (wf_glue_inv _ _ _ _ _ _ HT) as (WB & WT & Tf).
  pose proof (gsem_ty_cof a _ _ _ (wf_ty_wf_ctx _ _ _ WB) IB) as IB'.
  pose proof (gsem_W_equiv _ _ _ _ WT (wf_ty_cof_cons _ a _ _ WB) IT IB') as IE.
  split; [exact Tf | split; [exact (gsem_tm_inst _ _ _ _ IE If) |]].
  destruct IB as (lb & Ib), IT as (lt & It), IE as (le & Ie).
  exists (max lb (max lt le)); intros l Hl.
  assert (Lb : lb <= l) by lia.
  assert (Lt : lt <= l) by lia.
  assert (Le : le <= l) by lia.
  split; [| split]; intros Delta tau rho delta H.
  - exact (gty_cumu lb _ _ _ _ _ _ Lb (Ib _ _ _ _ H)).
  - exact (gty_cumu lt _ _ _ _ _ _ Lt (It _ _ _ _ H)).
  - exact (gty_cumu le _ _ _ _ _ _ Le (Ie _ _ _ _ H)).
Qed.
