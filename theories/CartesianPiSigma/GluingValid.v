(** The glued validity of a line in C1c, toward the rule of [com] in the
    glued judgments (GluingSemantic.v): a type [A] of [Γ] under [φ] is
    valid at a substitution [ζ] of dimensions and a syntactic
    substitution [σ] of [Γ] into [Δ] when, by recursion on [A], the
    endpoints of its path types have glued instances, and at Π and Σ
    the domain is valid at [ζ] and [σ] and the family at the domain's
    glued terms consed to [σ], after any renaming and substitution of
    dimensions. A family's instance [B[u/x]] is then the family at
    [u · σ], with no substitution lemma of evaluation, which the glued
    judgments, evaluating a term under an environment and not its
    instance, lack. The validity is invariant under pointwise equal
    substitutions, and closed under renaming and substitution of
    dimensions.

    Source: Written here, toward Hu, Jang and Pientka, Normalization by
    evaluation for modal dependent type theory, JFP 33, 2023, §7.5
    (Theorem 7.4, the fundamental theorem, p. 36, whose proof the paper
    leaves to its Agda development), after C1c's NbeKanLine.v ([ckv]),
    whose validity of a line at every substitution of dimensions this
    states for the glued judgments, at syntactic substitutions, and
    with OpenComputability.v's Kripke quantification over renamings
    and substitutions of dimensions.

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.GluingSim, CartesianPiSigma.ContextLaws,
    CartesianPiSigma.SubstInstances, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPiSigma Require Export GluingSim.
From Loquat.CartesianPiSigma Require Import ContextLaws SubstInstances.
Import ListNotations.

(** * The validity *)

(** [gkv φ Γ A Δ ζ σ]: [A] is valid at [ζ] and [σ], whose instance
    [A[ζ][σ]] is a type of [Δ] under [φ[ζ]]. *)
Fixpoint gkv (phi : list cof) (Gamma : list ty) (A : ty) (Delta : list ty)
  (zeta : nat -> dim) (sigma : nat -> tm) {struct A} : Prop :=
  match A with
  | TBool => True
  | TPi A1 B | TSigma A1 B =>
      gkv phi Gamma A1 Delta zeta sigma /\
      forall zeta' xi Delta', ren_ok xi (dctx zeta' Delta) Delta' ->
      wf_ctx (map (csubst (dcomp zeta' zeta)) phi) Delta' ->
      forall u,
      has_ty (map (csubst (dcomp zeta' zeta)) phi) Delta' u
        (ty_ren xi (ty_dsubst zeta' (ty_subst sigma (ty_dsubst zeta A1)))) ->
      glued_has_ty (map (csubst (dcomp zeta' zeta)) phi) Delta' u
        (ty_ren xi (ty_dsubst zeta' (ty_subst sigma (ty_dsubst zeta A1)))) ->
      gkv phi (A1 :: Gamma) B Delta' (dcomp zeta' zeta)
        (scons u (fun n => tm_ren xi (tm_dsubst zeta' (sigma n))))
  | TPath A1 a0 a1 =>
      gkv (cshift_ctx phi) (dshift_ctx Gamma) A1 (dshift_ctx Delta) (dup zeta) (dlift sigma) /\
      glued_has_ty (map (csubst zeta) phi) Delta (tm_subst sigma (tm_dsubst zeta a0))
        (ty_subst sigma (ty_dsubst zeta (ty_dsubst1 d0 A1))) /\
      glued_has_ty (map (csubst zeta) phi) Delta (tm_subst sigma (tm_dsubst zeta a1))
        (ty_subst sigma (ty_dsubst zeta (ty_dsubst1 d1 A1)))
  end.

(** [gline φ Γ A]: the line [A], a type of [Γ] under [φ] and one more
    dimension, is valid at the identity. *)
Definition gline (phi : list cof) (Gamma : list ty) (A : ty) : Prop :=
  gkv (cshift_ctx phi) (dshift_ctx Gamma) A (dshift_ctx Gamma) dvar var.

(** * Pointwise equal substitutions *)

Theorem gkv_ext A : forall phi Gamma Delta zeta zeta' sigma sigma',
  (forall n, zeta n = zeta' n) -> (forall n, sigma n = sigma' n) ->
  gkv phi Gamma A Delta zeta sigma -> gkv phi Gamma A Delta zeta' sigma'.
Proof.
  induction A as [| A1 IH1 B IHB | A1 IH1 B IHB | A1 IH1 a0 a1];
    intros phi Gamma Delta zeta zeta' sigma sigma' Hz Hs; cbn [gkv]; try easy.
  1, 2: intros [H1 H2]; split; [exact (IH1 _ _ _ _ _ _ _ Hz Hs H1) |];
    intros zeta'' xi Delta' Hxi HD u Hu Gu;
    assert (Hz' : forall n, dcomp zeta'' zeta n = dcomp zeta'' zeta' n)
      by (intros n; unfold dcomp; now rewrite Hz);
    rewrite <- (map_csubst_ext _ _ _ Hz'), <- (ty_subst_ext _ _ _ Hs),
      <- (ty_dsubst_ext _ _ _ Hz) in *;
    refine (IHB _ _ _ _ _ _ _ Hz' _ (H2 zeta'' xi Delta' Hxi HD u Hu Gu));
    apply scons_ext; intros n; now rewrite Hs.
  intros (H1 & H0 & H1'); split; [| split].
  - refine (IH1 _ _ _ _ _ _ _ (dup_seq _ _ Hz) _ H1).
    intros n; unfold dlift; now rewrite Hs.
  - rewrite <- (map_csubst_ext _ _ _ Hz), <- (ty_subst_ext _ _ _ Hs), <- (tm_subst_ext _ _ _ Hs),
      <- (ty_dsubst_ext _ _ _ Hz), <- (tm_dsubst_ext _ _ _ Hz); exact H0.
  - rewrite <- (map_csubst_ext _ _ _ Hz), <- (ty_subst_ext _ _ _ Hs), <- (tm_subst_ext _ _ _ Hs),
      <- (ty_dsubst_ext _ _ _ Hz), <- (tm_dsubst_ext _ _ _ Hz); exact H1'.
Qed.

(** * Renaming and substitution of dimensions *)

Theorem gkv_kripke A : forall phi Gamma Delta zeta sigma,
  gkv phi Gamma A Delta zeta sigma ->
  forall zeta' xi Delta', ren_ok xi (dctx zeta' Delta) Delta' ->
  wf_ctx (map (csubst (dcomp zeta' zeta)) phi) Delta' ->
  gkv phi Gamma A Delta' (dcomp zeta' zeta) (fun n => tm_ren xi (tm_dsubst zeta' (sigma n))).
Proof.
  induction A as [| A1 IH1 B IHB | A1 IH1 B IHB | A1 IH1 a0 a1];
    intros phi Gamma Delta zeta sigma H zeta' xi Delta' Hxi HD; cbn [gkv] in H |- *; try easy.
  1, 2: destruct H as [H1 H2]; split; [exact (IH1 _ _ _ _ _ H1 _ _ _ Hxi HD) |];
    intros zeta'' xi' Delta'' Hxi' HD' u Hu Gu;
    assert (Ez : forall n, dcomp (dcomp zeta'' zeta') zeta n = dcomp zeta'' (dcomp zeta' zeta) n)
      by (intros n; unfold dcomp; symmetry; apply dsubst_comp);
    assert (Hxi2 : ren_ok (fun n => xi' (xi n)) (dctx (dcomp zeta'' zeta') Delta) Delta'')
      by (unfold dcomp; rewrite <- dctx_comp;
          exact (ren_ok_comp _ _ _ _ _ (ren_ok_dsubst zeta'' _ _ _ Hxi) Hxi'));
    assert (ET : ty_ren xi' (ty_dsubst zeta''
                   (ty_subst (fun n => tm_ren xi (tm_dsubst zeta' (sigma n)))
                      (ty_dsubst (dcomp zeta' zeta) A1)))
                 = ty_ren (fun n => xi' (xi n))
                     (ty_dsubst (dcomp zeta'' zeta') (ty_subst sigma (ty_dsubst zeta A1))))
      by (rewrite !ty_inst_comp, (ty_dsubst_ext _ _ _ Ez); apply ty_subst_ext; intros n;
          apply inst_inst);
    rewrite ET, <- (map_csubst_ext _ _ _ Ez) in Hu, Gu;
    rewrite <- (map_csubst_ext _ _ _ Ez) in HD';
    refine (gkv_ext _ _ _ _ _ _ _ _ Ez _ (H2 _ _ _ Hxi2 HD' u Hu Gu));
    apply scons_ext; intros n; symmetry; apply inst_inst.
  destruct H as (H1 & H0 & H1'); split; [| split].
  - (* The line, under the dimension, by induction. *)
    assert (Hxi' : ren_ok xi (dctx (dup zeta') (dshift_ctx Delta)) (dshift_ctx Delta'))
      by (rewrite <- dshift_ctx_dsubst; exact (ren_ok_dshift _ _ _ Hxi)).
    assert (HD' : wf_ctx (map (csubst (dcomp (dup zeta') (dup zeta))) (cshift_ctx phi))
                    (dshift_ctx Delta')).
    { rewrite (map_csubst_ext _ _ _ (dcomp_dup_dup_seq zeta' zeta)), <- cshift_ctx_dsubst.
      exact (wf_ctx_dshift _ _ HD). }
    refine (gkv_ext _ _ _ _ _ _ _ _ (dcomp_dup_dup_seq zeta' zeta) _
      (IH1 _ _ _ _ _ H1 _ _ _ Hxi' HD')).
    intros n; unfold dlift, tm_dshift at 1; rewrite tm_dsubst_up_shift.
    unfold tm_dshift; rewrite tm_dsubst_ren; reflexivity.
  - (* The endpoints, by the closure of the glued judgments. *)
    pose proof (glued_has_ty_ren xi _ _ _ _ _ (glued_has_ty_dsubst zeta' _ _ _ _ H0) Hxi) as G.
    rewrite map_csubst_comp, ty_inst_comp, tm_inst_comp in G; exact G.
  - pose proof (glued_has_ty_ren xi _ _ _ _ _ (glued_has_ty_dsubst zeta' _ _ _ _ H1') Hxi) as G.
    rewrite map_csubst_comp, ty_inst_comp, tm_inst_comp in G; exact G.
Qed.

(** * Instances *)

(** An instance [A[ζ][σ]] is valid at [ζ'] and [σ'] when [A] is valid
    at the composite substitutions. *)
Theorem gkv_inst A : forall phi phi' Gamma Gamma' Delta zeta sigma zeta' sigma',
  phi' = map (csubst zeta) phi ->
  gkv phi Gamma A Delta (dcomp zeta' zeta)
    (fun n => tm_subst sigma' (tm_dsubst zeta' (sigma n))) ->
  gkv phi' Gamma' (ty_subst sigma (ty_dsubst zeta A)) Delta zeta' sigma'.
Proof.
  induction A as [| A1 IH1 B IHB | A1 IH1 B IHB | A1 IH1 a0 a1];
    intros phi phi' Gamma Gamma' Delta zeta sigma zeta' sigma' -> H;
    cbn [gkv ty_dsubst ty_subst] in H |- *; try easy.
  1, 2: destruct H as [H1 H2]; split; [exact (IH1 _ _ _ _ _ _ _ _ _ eq_refl H1) |];
    intros zeta'' xi Delta' Hxi HD u Hu Gu;
    assert (Ez : forall n, dcomp zeta'' (dcomp zeta' zeta) n = dcomp (dcomp zeta'' zeta') zeta n)
      by (intros n; unfold dcomp; apply dsubst_comp);
    rewrite map_csubst_comp, <- (map_csubst_ext _ _ _ Ez) in HD, Hu, Gu;
    rewrite ty_inst_inst in Hu, Gu;
    refine (IHB _ _ _ _ _ _ _ _ _ eq_refl _);
    refine (gkv_ext _ _ _ _ _ _ _ _ Ez _ (H2 _ _ _ Hxi HD u Hu Gu));
    intros [| n]; [reflexivity |]; cbn [scons up];
    rewrite tm_dsubst_ren, tm_subst_ren; apply tm_inst_comp.
  destruct H as (H1 & H0 & H1'); rewrite map_csubst_comp, !tm_inst_inst; split; [| split].
  - (* The line, under the dimension. *)
    refine (IH1 _ _ _ _ _ _ _ _ _ (cshift_ctx_dsubst zeta phi) _).
    refine (gkv_ext _ _ _ _ _ _ _ _ (fun n => eq_sym (dcomp_dup_dup_seq zeta' zeta n)) _ H1).
    intros n; unfold dlift at 1; rewrite <- tm_subst_dshift, <- tm_dsubst_up_shift; reflexivity.
  - replace (ty_dsubst1 d0 (ty_subst (dlift sigma) (ty_dsubst (dup zeta) A1)))
      with (ty_subst sigma (ty_dsubst zeta (ty_dsubst1 d0 A1)))
      by now rewrite ty_dsubst_dsubst1, ty_subst_dsubst1.
    rewrite ty_inst_inst; exact H0.
  - replace (ty_dsubst1 d1 (ty_subst (dlift sigma) (ty_dsubst (dup zeta) A1)))
      with (ty_subst sigma (ty_dsubst zeta (ty_dsubst1 d1 A1)))
      by now rewrite ty_dsubst_dsubst1, ty_subst_dsubst1.
    rewrite ty_inst_inst; exact H1'.
Qed.

(** A type valid at the identity is valid at the identity under a
    substitution of dimensions. *)
Corollary gkv_dsubst zeta phi phi' Gamma Gamma' A Delta Delta' :
  phi' = map (csubst zeta) phi -> gkv phi Gamma A Delta dvar var ->
  ren_ok (fun n => n) (dctx zeta Delta) Delta' -> wf_ctx phi' Delta' ->
  gkv phi' Gamma' (ty_dsubst zeta A) Delta' dvar var.
Proof.
  intros -> H Hxi HD; pose proof (gkv_kripke _ _ _ _ _ _ H zeta _ _ Hxi HD) as K.
  rewrite <- (ty_subst_id (ty_dsubst zeta A)).
  apply (gkv_inst A _ _ Gamma _ _ _ _ _ _ eq_refl).
  refine (gkv_ext _ _ _ _ _ _ _ _ _ _ K); intros n; [symmetry; apply dsubst_id | reflexivity].
Qed.

(** * Examples *)

(** [bool] is valid everywhere. *)
Example gkv_bool phi Gamma Delta zeta sigma : gkv phi Gamma TBool Delta zeta sigma.
Proof. exact I. Qed.
