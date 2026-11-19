(** A glued substitution of C5 at a stage [δ] is one at [δ]'s instance
    of its context and cofibrations, at the identity stage
    ([genv_dctx]), the converse of GluingGuardDsubst.v's
    [genv_dsubst] at [ζ := δ]: its substitutions are related at the
    instance context by GluingGuardEnv.v's [csub_per_dctx], and each
    variable's gluing moves along the model's equality of a type at [δ]
    with its instance at the identity stage. A value that a glued
    substitution reads at [δ], such as the cofibration of a pair
    (NbeIdJPair.v), is a cofibration of the instance context, where a
    guarded judgment takes it. Part (n5d5e4c4c1) of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C5's GluingGuardDsubst.v
    ([genv_dsubst]) run backwards.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import GluingGuardDsubst GluingGuardEnv.
Import ListNotations.

(** * A type at a stage and its instance at the identity stage *)

(** A term glued at a type at the stage [δ] is glued at the type's
    instance at the identity stage. *)
Lemma gl_dctx l k A rho delta Delta T u x : cereg rho ->
  cteq k A rho delta A rho delta -> cper A rho delta x x ->
  gl l A rho delta Delta T u x -> gl (max l k) (ty_dsubst delta A) rho dvar Delta T u x.
Proof.
  intros Gr C Hx Hl.
  refine (gl_model _ _ _ _ _ _ _ _ _ _ _ _ _ Gr Gr _ _ Hl).
  - apply (cteq_dsubst_r _ _ _ _ _ _ _ _ Gr Gr).
    exact (cteq_eenv _ _ _ _ _ _ _ _ _ _ _ Gr Gr Gr Gr (ceenv_refl _) (seq_refl _) (ceenv_refl _)
      (seq_sym _ _ (dcomp_id_l delta)) C).
  - exact (proj2 (cper_ty_dsubst_seq _ _ _ _ _ _ _ Gr (dcomp_id_l delta)) Hx).
Qed.

(** * Glued substitutions *)

Theorem genv_dctx phi Gamma Delta tau rho delta : genv phi Gamma Delta tau rho delta ->
  genv (map (csubst delta) phi) (dctx delta Gamma) Delta tau rho dvar.
Proof.
  intros Hg; pose proof Hg as (Hs & HG & HD & Gr & Hp & H).
  split.
  { intros c Hc; apply in_map_iff in Hc as (c0 & <- & Hc0).
    apply (proj2 (CartesianInterval_Conj.Semantics.sat_csubst _ _ _)).
    exact (proj2 (sat_dvar_iff _ _) (Hs c0 Hc0)). }
  split; [exact (proj1 judg_dsubst _ _ HG delta) | split; [exact HD | split; [exact Gr | split]]].
  - refine (csub_per_sext _ _ _ _ _ _ _ _ (fun n => eq_refl) (fun n => eq_refl)
      (csub_per_dctx delta dvar rho rho Gr Gr Gamma var var _)).
    exact (csub_per_ext _ _ _ _ _ _ _ _ _ Gr Gr Gr Gr (ceenv_refl _) (ceenv_refl _)
      (seq_sym _ _ (dcomp_id_l delta)) Hp).
  - intros n B Hn; destruct (in_ctx_dsubst_inv _ _ _ _ Hn) as (A & HA & ->).
    destruct (H _ _ HA) as (Hy & l & Hl).
    rewrite ty_dsubst_id; split; [exact Hy |].
    destruct (genv_cteq _ _ _ _ _ _ _ _ (TE_refl _ _ _ (in_ctx_wf _ _ _ _ HG HA)) Hg) as (k & C).
    exists (max l k).
    exact (gl_dctx _ _ _ _ _ _ _ _ _ Gr C (genv_cper _ _ _ _ _ _ _ _ HA Hg) Hl).
Qed.

(** * Examples *)

(** The empty glued substitution at any stage is one at the identity
    stage. *)
Example genv_dctx_nil rho (delta : stage) : cereg rho ->
  genv [] [] [] var rho dvar.
Proof.
  intros Gr; exact (genv_dctx [] [] [] var rho delta (genv_nil_at [] rho delta (C_nil []) Gr)).
Qed.
