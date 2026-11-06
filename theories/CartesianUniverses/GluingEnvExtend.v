(** Extending a glued substitution of C4's gluing family (GluingEnv.v) by a
    glued value, and the judgments at a glued substitution, toward the semantic
    judgments of GluingSemantic.v. Part (n4d3) of C4's Norm
    (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingEnv.v (CartesianCircle).
    Departures: a weakened type's closure is not its closure, so extending a
    substitution moves its entries along the model ([gl_model]), where C3's
    shapes ignore weakening.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingEnv,
    CartesianUniverses.CtxConv, CartesianUniverses.Functionality,
    CartesianUniverses.NbeCsemSubst, Stdlib.

    License: MIT. *)

From Stdlib Require Import List PeanoNat.
From Loquat.CartesianUniverses Require Export GluingEnv.
From Loquat.CartesianUniverses Require Import CtxConv Functionality NbeCsemSubst.
Import ListNotations.

(** ** By a glued value *)

(** A term glued at a closure is glued at its weakened type under the
    environment extended by anything. *)
Lemma gl_weaken l k A rho delta x Delta T u c : cereg rho -> creg x ->
  cteq k A rho delta A rho delta -> cper A rho delta c c ->
  gl l A rho delta Delta T u c -> gl (max l k) (ty_ren S A) (ccons x rho) delta Delta T u c.
Proof.
  intros Gr Rx C Hc H.
  assert (Gc : cereg (ccons x rho)) by exact (cereg_ccons _ _ Rx Gr).
  assert (C1 : cteq k (ty_ren S A) (ccons x rho) delta A rho delta) by exact (proj2 (cteq_ty_ren_l k A S (ccons x rho) delta A rho delta Gc Gr) C).
  refine (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gc (cteq_sym _ _ _ _ _ _ _ Gc Gr C1) _ H).
  exact (proj2 (cper_ty_ren A S (ccons x rho) delta c c Gc) Hc).
Qed.

Theorem genv_cons phi Gamma Delta tau rho delta A b x l : genv phi Gamma Delta tau rho delta -> wf_ty phi Gamma A ->
  cper A rho delta x x -> gtie Delta (ty_subst tau (ty_dsubst delta A)) b x ->
  gl l A rho delta Delta (ty_subst tau (ty_dsubst delta A)) b x ->
  genv phi (A :: Gamma) Delta (scons b tau) (ccons x rho) delta.
Proof.
  intros Hg HA Hx Hy Hb; pose proof Hg as (Hs & HG & HD & Gr & Hp & H).
  pose proof (proj1 (cper_reg _ _ _ _ _ Hx)) as Rx.
  assert (Gc : cereg (ccons x rho)) by exact (cereg_ccons _ _ Rx Gr).
  split; [exact Hs | split; [exact (C_cons _ _ _ HG HA) | split; [exact HD | split; [exact Gc | split]]]].
  - refine (csub_per_sext _ _ _ _ _ _ _ _ _ _ (csub_per_up _ _ _ _ _ _ _ _ _ Gr Gr Hp _));
      [intros [| n]; reflexivity | intros [| n]; reflexivity | rewrite ty_subst_id; exact Hx].
  - intros n B Hn; inversion Hn as [? ? | ? ? ? m Hm]; subst.
    + rewrite ty_dsubst_ren, ty_subst_ren; split; [exact Hy |].
      destruct (genv_cteq _ _ _ _ _ _ _ _ (TE_refl _ _ _ HA) Hg) as (k & C).
      exists (max l k); exact (gl_weaken _ _ _ _ _ _ _ _ _ _ Gr Rx C Hx Hb).
    + rewrite ty_dsubst_ren, ty_subst_ren.
      destruct (H _ _ Hm) as (Hy' & l' & Hl); split; [exact Hy' |].
      destruct (genv_cteq _ _ _ _ _ _ _ _ (TE_refl _ _ _ (in_ctx_wf _ _ _ _ HG Hm)) Hg) as (k & C).
      exists (max l' k); exact (gl_weaken _ _ _ _ _ _ _ _ _ _ Gr Rx C (genv_cper _ _ _ _ _ _ _ _ Hm Hg) Hl).
Qed.

(** ** Judgments at a glued substitution *)

Section Instances.
  Variables (phi : list cof) (Gamma Delta : list ty) (tau : nat -> tm) (rho : cenv) (delta : stage).
  Hypothesis Hg : genv phi Gamma Delta tau rho delta.

  Lemma genv_ok : subst_ok [] tau (dctx delta Gamma) Delta.
  Proof.
    pose proof Hg as (_ & _ & _ & _ & _ & H); intros n B Hn.
    apply in_ctx_dsubst_inv in Hn as (A & HA & ->).
    destruct (H _ _ HA) as (_ & l & Hl); exact (gl_typed _ _ _ _ _ _ _ _ Hl).
  Qed.

  Lemma genv_wf_ty A : wf_ty phi Gamma A -> wf_ty [] Delta (ty_subst tau (ty_dsubst delta A)).
  Proof.
    pose proof Hg as (Hs & _ & HD & _); intros H.
    exact (wf_ty_subst _ _ _ _ _ (wf_ty_inst _ _ _ _ H Hs) genv_ok HD).
  Qed.

  Lemma genv_has_ty t A : has_ty phi Gamma t A ->
    has_ty [] Delta (tm_subst tau (tm_dsubst delta t)) (ty_subst tau (ty_dsubst delta A)).
  Proof.
    pose proof Hg as (Hs & _ & HD & _); intros H.
    exact (has_ty_subst _ _ _ _ _ _ (has_ty_inst _ _ _ _ _ H Hs) genv_ok HD).
  Qed.

  Lemma genv_ty_eq A B : ty_eq phi Gamma A B ->
    ty_eq [] Delta (ty_subst tau (ty_dsubst delta A)) (ty_subst tau (ty_dsubst delta B)).
  Proof.
    pose proof Hg as (Hs & _ & HD & _); intros H.
    exact (ty_eq_subst _ _ _ _ _ _ (ty_eq_inst _ _ _ _ _ H Hs) genv_ok HD).
  Qed.

  Lemma genv_tm_eq t u A : tm_eq phi Gamma t u A ->
    tm_eq [] Delta (tm_subst tau (tm_dsubst delta t)) (tm_subst tau (tm_dsubst delta u)) (ty_subst tau (ty_dsubst delta A)).
  Proof.
    pose proof Hg as (Hs & _ & HD & _); intros H.
    exact (proj2 (proj2 (proj2 (proj2 judg_subst))) _ _ _ _ _ (tm_eq_inst _ _ _ _ _ _ H Hs) _ _ genv_ok HD).
  Qed.
End Instances.
