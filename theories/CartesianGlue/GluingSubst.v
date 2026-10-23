(** Glued substitutions of C2, toward the fundamental lemma of the
    glued judgments: a substitution [ζ] of dimensions and a syntactic
    substitution [σ] of [Γ] under [φ] into [Δ] under [φ[ζ]] are glued
    when each [σ n] is typed and glued (GluingSemantic.v) at its type's
    instance [A[ζ][σ]]. The fundamental lemma holds at every glued
    substitution, since the glued judgments, which evaluate a term
    under an environment and not its instance, are not closed under
    substitution of terms. Glued substitutions are closed under
    renaming and substitution of dimensions, extension under a binder
    of a term ([up]) or of a dimension ([dlift]), extension by a glued
    term, and more cofibrations, and the identity is one; a judgment's
    instance at one is a judgment. Part (d6c6a) of C2's Dec
    (docs/plans/c2-dec.md).

    Source: Written here, following C1c's GluingSubst.v
    (CartesianPiSigma), and through it Hu, Jang and Pientka,
    Normalization by evaluation for modal dependent type theory, JFP
    33, 2023, §7.5 (Theorem 7.4, the fundamental theorem, p. 36), whose
    glued substitutions are glued environments. Glue types enter only
    through the glued judgments.

    System: CartesianGlue. Layer: algorithms.
    Dependencies: CartesianGlue.GluingSim, CartesianGlue.ContextLaws,
    CartesianGlue.SubstInstances, CartesianGlue.Substitution,
    CartesianGlue.Functionality, CartesianGlue.Renaming,
    CartesianGlue.DimStability, CartesianInterval.Stability,
    CartesianInterval.Stages, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stability Stages.
From Loquat.CartesianGlue Require Export GluingSim.
From Loquat.CartesianGlue Require Import ContextLaws SubstInstances Substitution Functionality
  Renaming DimStability.
Import ListNotations.

(** * Glued substitutions *)

Definition glued_subst (phi : list cof) (Gamma Delta : list ty) (zeta : nat -> dim)
  (sigma : nat -> tm) : Prop :=
  wf_ctx (map (csubst zeta) phi) Delta /\
  subst_ok (map (csubst zeta) phi) sigma (dctx zeta Gamma) Delta /\
  forall n A, in_ctx Gamma n A ->
    glued_has_ty (map (csubst zeta) phi) Delta (sigma n) (ty_subst sigma (ty_dsubst zeta A)).

(** * Instances of judgments *)

Lemma wf_ty_gsub phi Gamma A Delta zeta sigma :
  wf_ty phi Gamma A -> glued_subst phi Gamma Delta zeta sigma ->
  wf_ty (map (csubst zeta) phi) Delta (ty_subst sigma (ty_dsubst zeta A)).
Proof.
  intros H (HD & Hs & _).
  exact (wf_ty_subst _ _ _ _ _ (proj1 (proj2 judg_dsubst) _ _ _ H zeta) Hs HD).
Qed.

Lemma has_ty_gsub phi Gamma t A Delta zeta sigma :
  has_ty phi Gamma t A -> glued_subst phi Gamma Delta zeta sigma ->
  has_ty (map (csubst zeta) phi) Delta (tm_subst sigma (tm_dsubst zeta t))
    (ty_subst sigma (ty_dsubst zeta A)).
Proof.
  intros H (HD & Hs & _).
  exact (has_ty_subst _ _ _ _ _ _ (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ H zeta) Hs HD).
Qed.

Lemma ty_eq_gsub phi Gamma A B Delta zeta sigma :
  ty_eq phi Gamma A B -> glued_subst phi Gamma Delta zeta sigma ->
  ty_eq (map (csubst zeta) phi) Delta (ty_subst sigma (ty_dsubst zeta A))
    (ty_subst sigma (ty_dsubst zeta B)).
Proof.
  intros H (HD & Hs & _).
  exact (ty_eq_subst _ _ _ _ _ _ (proj1 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ H zeta) Hs HD).
Qed.

Lemma tm_eq_gsub phi Gamma t u A Delta zeta sigma :
  tm_eq phi Gamma t u A -> glued_subst phi Gamma Delta zeta sigma ->
  tm_eq (map (csubst zeta) phi) Delta (tm_subst sigma (tm_dsubst zeta t))
    (tm_subst sigma (tm_dsubst zeta u)) (ty_subst sigma (ty_dsubst zeta A)).
Proof.
  intros H (HD & Hs & _).
  exact (proj2 (proj2 (proj2 (proj2 judg_subst))) _ _ _ _ _
           (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ H zeta) _ _ Hs HD).
Qed.

(** * The laws *)

Lemma glued_subst_id phi Gamma : wf_ctx phi Gamma -> glued_subst phi Gamma Gamma dvar var.
Proof.
  intros HG; unfold glued_subst; rewrite map_csubst_id; split; [exact HG | split].
  - intros n A Hn; rewrite dctx_id in Hn; rewrite ty_subst_id; exact (T_var _ _ _ _ HG Hn).
  - intros n A Hn; rewrite ty_dsubst_id, ty_subst_id; exact (glued_T_var _ _ _ _ Hn).
Qed.

Lemma glued_subst_kripke phi Gamma Delta zeta sigma zeta' xi Delta' :
  glued_subst phi Gamma Delta zeta sigma -> ren_ok xi (dctx zeta' Delta) Delta' ->
  wf_ctx (map (csubst (dcomp zeta' zeta)) phi) Delta' ->
  glued_subst phi Gamma Delta' (dcomp zeta' zeta) (fun n => tm_ren xi (tm_dsubst zeta' (sigma n))).
Proof.
  intros (HD & Hs & Hg) Hxi HD'; split; [exact HD' | split].
  - intros n B Hn; destruct (in_ctx_dsubst_inv _ _ _ _ Hn) as (A & HA & ->).
    pose proof (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ (Hs _ _ (in_ctx_dsubst zeta _ _ _ HA))
      zeta') as H.
    rewrite map_csubst_comp in H.
    pose proof (proj1 (proj2 (proj2 judg_ren)) _ _ _ _ H _ _ Hxi HD') as H'.
    rewrite ty_inst_comp in H'; exact H'.
  - intros n A HA.
    pose proof (glued_has_ty_ren _ _ _ _ _ _ (glued_has_ty_dsubst zeta' _ _ _ _ (Hg _ _ HA)) Hxi)
      as G.
    rewrite map_csubst_comp, ty_inst_comp in G; exact G.
Qed.

Lemma glued_subst_up phi Gamma Delta zeta sigma A :
  glued_subst phi Gamma Delta zeta sigma ->
  wf_ty (map (csubst zeta) phi) Delta (ty_subst sigma (ty_dsubst zeta A)) ->
  glued_subst phi (A :: Gamma) (ty_subst sigma (ty_dsubst zeta A) :: Delta) zeta (up sigma).
Proof.
  intros (HD & Hs & Hg) HA; pose proof (C_cons _ _ _ HD HA) as HD'.
  split; [exact HD' | split; [exact (subst_ok_up _ _ _ _ _ Hs HD') |]].
  intros n B Hn; inversion Hn as [? ? | ? ? B' ? Hn']; subst;
    rewrite ty_dsubst_ren, ty_subst_up_shift.
  - apply glued_T_var; constructor.
  - exact (glued_has_ty_ren _ _ _ _ _ _ (Hg _ _ Hn') (ren_ok_shift _ _)).
Qed.

Lemma glued_subst_cons phi Gamma Delta zeta sigma A u :
  glued_subst phi Gamma Delta zeta sigma ->
  has_ty (map (csubst zeta) phi) Delta u (ty_subst sigma (ty_dsubst zeta A)) ->
  glued_has_ty (map (csubst zeta) phi) Delta u (ty_subst sigma (ty_dsubst zeta A)) ->
  glued_subst phi (A :: Gamma) Delta zeta (scons u sigma).
Proof.
  intros (HD & Hs & Hg) Hu Gu; split; [exact HD | split].
  - intros n B Hn; inversion Hn as [? ? | ? ? B' ? Hn']; subst; rewrite ty_subst_ren;
      [exact Hu | exact (Hs _ _ Hn')].
  - intros n B Hn; inversion Hn as [? ? | ? ? B' ? Hn']; subst; rewrite ty_dsubst_ren, ty_subst_ren;
      [exact Gu | exact (Hg _ _ Hn')].
Qed.

Lemma glued_subst_dlift phi Gamma Delta zeta sigma :
  glued_subst phi Gamma Delta zeta sigma ->
  glued_subst (cshift_ctx phi) (dshift_ctx Gamma) (dshift_ctx Delta) (dup zeta) (dlift sigma).
Proof.
  intros (HD & Hs & Hg); unfold glued_subst; rewrite <- cshift_ctx_dsubst.
  split; [exact (wf_ctx_dshift _ _ HD) | split].
  - rewrite <- dshift_ctx_dsubst; exact (subst_ok_dshift _ _ _ _ Hs).
  - intros n B Hn; destruct (in_ctx_dshift_inv _ _ _ Hn) as (A & HA & ->).
    pose proof (glued_has_ty_dsubst dshift _ _ _ _ (Hg _ _ HA)) as G.
    rewrite dctx_dshift in G; rewrite ty_dsubst_up_shift, ty_subst_dshift; exact G.
Qed.

Lemma glued_subst_cof phi a Gamma Delta zeta sigma :
  glued_subst phi Gamma Delta zeta sigma -> glued_subst (a :: phi) Gamma Delta zeta sigma.
Proof.
  intros (HD & Hs & Hg); cbn [map]; split; [exact (wf_ctx_cof_weaken _ _ _ HD) |].
  split; [exact (subst_ok_cof _ _ _ _ _ Hs) |].
  intros n A HA; exact (glued_has_ty_cof_le _ _ _ _ _ (Hg _ _ HA) (cof_le_tl _ _)).
Qed.

(** * Examples *)

(** The identity substitution of a context of one boolean is glued. *)
Example glued_subst_bool phi : glued_subst phi [TBool] [TBool] dvar var.
Proof. apply glued_subst_id, C_cons; [apply C_nil | apply W_bool, C_nil]. Qed.
