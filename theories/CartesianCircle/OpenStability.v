(** Closure of C3's computability predicates for open terms and types
    (OpenComputability.v, OpenTypes.v) under substitution of dimensions
    and under typed renaming of term variables.

    Source: Written here, following C2's OpenStability.v
    (CartesianGlue), whose proofs these restate for C3, and through it
    C1c's and Huber, Canonicity for Cubical Type Theory, arXiv
    1607.04156v2, Lemma 3.6 (Monotonicity/Substitution, p. 10). At the
    circle the proofs are those at [bool], since the circle's normal
    forms, as [bool]'s, are closed under renaming.

    System: CartesianCircle. Layer: semantic metatheory.
    Dependencies: CartesianCircle.OpenTypes, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianCircle Require Export OpenTypes.
Import ListNotations.

(** * Substitution of dimensions *)

Theorem ocomp_dsubst sigma Gamma A u :
  ocomp Gamma A u -> ocomp (dctx sigma Gamma) (ty_dsubst sigma A) (tm_dsubst sigma u).
Proof.
  intros Hu'; pose proof (has_ty_dsubst sigma _ _ _ (ocomp_typed _ _ _ Hu')) as Hs.
  revert Hu' Hs; destruct A as [| A B | A B | B a0 a1 | a T f B |]; cbn [ty_dsubst]; intros Hu' Hs.
  - rewrite ocomp_bool in *; destruct Hu' as [_ H]; split; [exact Hs |].
    intros rho; rewrite dctx_comp, tm_dsubst_comp; apply H.
  - rewrite ocomp_pi in *; destruct Hu' as [_ H]; split; [exact Hs |].
    intros rho xi Delta Hxi HD a Ha; rewrite dctx_comp in Hxi.
    rewrite tm_dsubst_comp, !ty_dsubst_comp in *; exact (H _ _ _ Hxi HD a Ha).
  - rewrite ocomp_sigma in *; destruct Hu' as [_ H]; split; [exact Hs |].
    intros rho; rewrite dctx_comp, tm_dsubst_comp, !ty_dsubst_comp; apply H.
  - rewrite ocomp_path in *; destruct Hu' as [_ H]; split; [exact Hs |].
    intros rho r; rewrite dctx_comp, tm_dsubst_comp, ty_dsubst_dup_dscons; apply H.
  - rewrite ocomp_glue in *; destruct Hu' as (_ & HT & HB); split; [exact Hs | split].
    + intros rho Ha; rewrite csubst_comp in Ha.
      rewrite dctx_comp, tm_dsubst_comp, ty_dsubst_comp; exact (HT _ Ha).
    + intros rho xi Delta Hxi HD Ha a' f' Hf; rewrite dctx_comp in Hxi.
      rewrite csubst_comp in Ha, Hf; rewrite !ty_dsubst_comp, !tm_dsubst_comp in *.
      exact (HB _ _ _ Hxi HD Ha a' f' Hf).
  - rewrite ocomp_s1 in *; destruct Hu' as [_ H]; split; [exact Hs |].
    intros rho; rewrite dctx_comp, tm_dsubst_comp; apply H.
Qed.

Lemma ocompfam_dsubst sigma Gamma A B :
  ocompfam Gamma A B -> ocompfam (dctx sigma Gamma) (ty_dsubst sigma A) (ty_dsubst sigma B).
Proof.
  intros H rho xi Delta Hxi HD; rewrite dctx_comp in Hxi; rewrite !ty_dsubst_comp.
  exact (H _ _ _ Hxi HD).
Qed.

Theorem ocompty_dsubst sigma Gamma A :
  ocompty Gamma A -> ocompty (dctx sigma Gamma) (ty_dsubst sigma A).
Proof.
  intros HA; destruct (ocompty_wf _ _ HA) as [HG Hw].
  pose proof (wf_ctx_dsubst sigma _ HG) as HG'; pose proof (wf_ty_dsubst sigma _ _ Hw) as Hw'.
  revert HA Hw'; destruct A as [| A B | A B | B a0 a1 | a T f B |]; cbn [ty_dsubst]; intros HA Hw'.
  - now apply ocompty_bool.
  - rewrite ocompty_pi in *; destruct HA as (_ & _ & H).
    split; [exact HG' | split; [exact Hw' | exact (ocompfam_dsubst _ _ _ _ H)]].
  - rewrite ocompty_sigma in *; destruct HA as (_ & _ & H).
    split; [exact HG' | split; [exact Hw' | exact (ocompfam_dsubst _ _ _ _ H)]].
  - rewrite ocompty_path in *; destruct HA as (_ & _ & H & H0 & H1).
    split; [exact HG' | split; [exact Hw' | split; [| split]]].
    + intros rho r; rewrite dctx_comp, ty_dsubst_dup_dscons; apply H.
    + rewrite ty_dsubst1_dup; apply ocomp_dsubst with (sigma := sigma) in H0.
      unfold ty_dsubst1 in H0; rewrite ty_dsubst_dscons_comp in H0; exact H0.
    + rewrite ty_dsubst1_dup; apply ocomp_dsubst with (sigma := sigma) in H1.
      unfold ty_dsubst1 in H1; rewrite ty_dsubst_dscons_comp in H1; exact H1.
  - rewrite ocompty_glue in *; destruct HA as (_ & _ & HB & HT).
    split; [exact HG' | split; [exact Hw' | split]].
    + intros rho; rewrite dctx_comp, ty_dsubst_comp; apply HB.
    + intros rho Ha; rewrite csubst_comp in Ha.
      rewrite dctx_comp, !ty_dsubst_comp, tm_dsubst_comp; exact (HT _ Ha).
  - now apply ocompty_s1.
Qed.

(** * Typed renaming *)

Lemma kan_ok_ren_s1 xi Gamma Delta r r' a T b :
  ren_ok xi Gamma Delta -> wf_ctx [] Delta -> kan_ok [] Gamma TS1 r r' a T b ->
  kan_ok [] Delta TS1 r r' a (tm_ren xi T) (tm_ren xi b).
Proof.
  intros Hxi HD (_ & HT & Hb & HTb); pose proof (wf_ctx_dshift _ _ HD) as HDs.
  split; [| split; [| split]].
  - now apply W_s1.
  - exact (has_ty_ren _ _ _ _ _ _ (ren_ok_dshift _ _ _ Hxi) (wf_ctx_cof_weaken _ _ _ HDs) HT).
  - exact (has_ty_ren _ _ _ _ _ _ Hxi HD Hb).
  - rewrite <- tm_ren_dsubst1.
    exact (tm_eq_ren _ _ _ _ _ _ _ Hxi (wf_ctx_cof_weaken _ _ _ HD) HTb).
Qed.

Lemma s1v_ren Gamma u :
  s1v Gamma u -> forall xi Delta, ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
  s1v Delta (tm_ren xi u).
Proof.
  induction 1 as [Gamma u H | Gamma u i H | Gamma u e He H
    | Gamma u r r' a T b Hr Ha HT Hb Hk H HTs IHT Hbs IHb]; intros xi Delta Hxi HD;
    pose proof (tm_eq_ren _ _ _ _ _ _ _ Hxi HD H) as H'; cbn [tm_ren ty_ren] in H'.
  - now apply s1v_base.
  - now apply (s1v_loop _ _ i).
  - apply (s1v_ne _ _ (tm_ren xi e)); [now apply ne_ren | exact H'].
  - apply (s1v_fhcom _ _ r r' a (tm_ren xi T) (tm_ren xi b));
      [exact Hr | exact Ha | now apply normal_ren | now apply nf_ren
      | exact (kan_ok_ren_s1 _ _ _ _ _ _ _ _ Hxi HD Hk) | exact H' | |].
    + intros rho Hrho; rewrite tm_dsubst_ren; apply IHT; [exact Hrho | |].
      * exact (ren_ok_dsubst _ _ _ _ (ren_ok_dshift _ _ _ Hxi)).
      * exact (wf_ctx_dsubst _ _ (wf_ctx_dshift _ _ HD)).
    + intros rho; rewrite tm_dsubst_ren; apply IHb;
        [exact (ren_ok_dsubst _ _ _ _ Hxi) | exact (wf_ctx_dsubst _ _ HD)].
Qed.

Theorem ocomp_ren xi Gamma Delta A u :
  ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
  ocomp Gamma A u -> ocomp Delta (ty_ren xi A) (tm_ren xi u).
Proof.
  revert xi Gamma Delta u; induction A as [A IH] using ty_size_ind;
    intros xi Gamma Delta u Hxi HD Hu'.
  pose proof (has_ty_ren _ _ _ _ _ _ Hxi HD (ocomp_typed _ _ _ Hu')) as Hs.
  revert Hu' Hs; destruct A as [| A B | A B | B a0 a1 | a T f B |]; cbn [ty_ren]; intros Hu' Hs.
  - rewrite ocomp_bool in *; destruct Hu' as [_ H]; split; [exact Hs |].
    intros rho; destruct (H rho) as (v & Hv & Huv).
    exists (tm_ren xi v); split; [now apply nf_ren |]; rewrite tm_dsubst_ren.
    exact (tm_eq_ren _ _ _ _ _ _ _ (ren_ok_dsubst rho _ _ _ Hxi) (wf_ctx_dsubst rho _ HD) Huv).
  - rewrite ocomp_pi in *; destruct Hu' as [_ H]; split; [exact Hs |].
    intros rho zeta Theta Hz HT a Ha.
    rewrite tm_dsubst_ren, tm_ren_comp, ty_ren_dsubst_ren_up.
    rewrite ty_ren_dsubst_ren in Ha.
    exact (H _ _ _ (ren_ok_comp _ _ _ _ _ (ren_ok_dsubst rho _ _ _ Hxi) Hz) HT a Ha).
  - rewrite ocomp_sigma in *; destruct Hu' as [_ H]; split; [exact Hs |].
    intros rho; destruct (H rho) as [H1 H2].
    pose proof (ren_ok_dsubst rho _ _ _ Hxi) as Hxi'; pose proof (wf_ctx_dsubst rho _ HD) as HD'.
    rewrite tm_dsubst_ren, !ty_dsubst_ren; split.
    + exact (IH (ty_dsubst rho A) ltac:(size_tac) _ _ _ _ Hxi' HD' H1).
    + pose proof (IH (ty_subst1 (fst (tm_dsubst rho u)) (ty_dsubst rho B))
        ltac:(size_tac) _ _ _ _ Hxi' HD' H2) as H2'.
      rewrite ty_ren_subst1 in H2'; exact H2'.
  - rewrite ocomp_path in *; destruct Hu' as [_ H]; split; [exact Hs |].
    intros rho r; rewrite tm_dsubst_ren, ty_dsubst_ren.
    exact (IH (ty_dsubst (dscons r rho) B) ltac:(size_tac) _ _ _ _ (ren_ok_dsubst rho _ _ _ Hxi)
             (wf_ctx_dsubst rho _ HD) (H rho r)).
  - rewrite ocomp_glue in *; destruct Hu' as (_ & HT & HB); split; [exact Hs | split].
    + intros rho Ha; rewrite tm_dsubst_ren, ty_dsubst_ren.
      exact (IH (ty_dsubst rho T) ltac:(size_tac) _ _ _ _ (ren_ok_dsubst rho _ _ _ Hxi)
               (wf_ctx_dsubst rho _ HD) (HT rho Ha)).
    + intros rho zeta Theta Hz HT' Ha a' f' Hf.
      rewrite tm_dsubst_ren, tm_ren_comp, !ty_ren_dsubst_ren in *.
      exact (HB _ _ _ (ren_ok_comp _ _ _ _ _ (ren_ok_dsubst rho _ _ _ Hxi) Hz) HT' Ha a' f' Hf).
  - rewrite ocomp_s1 in *; destruct Hu' as [_ H]; split; [exact Hs |].
    intros rho; rewrite tm_dsubst_ren.
    exact (s1v_ren _ _ (H rho) _ _ (ren_ok_dsubst rho _ _ _ Hxi) (wf_ctx_dsubst rho _ HD)).
Qed.

Lemma ocompfam_ren xi Gamma Delta A B :
  ren_ok xi Gamma Delta ->
  ocompfam Gamma A B -> ocompfam Delta (ty_ren xi A) (ty_ren (up_ren xi) B).
Proof.
  intros Hxi H rho zeta Theta Hz HT.
  rewrite ty_ren_dsubst_ren, ty_ren_dsubst_ren_up.
  exact (H _ _ _ (ren_ok_comp _ _ _ _ _ (ren_ok_dsubst rho _ _ _ Hxi) Hz) HT).
Qed.

Theorem ocompty_ren xi Gamma Delta A :
  ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
  ocompty Gamma A -> ocompty Delta (ty_ren xi A).
Proof.
  revert xi Gamma Delta; induction A as [A IH] using ty_size_ind;
    intros xi Gamma Delta Hxi HD HA.
  pose proof (wf_ty_ren _ _ _ _ _ Hxi HD (proj2 (ocompty_wf _ _ HA))) as Hw.
  revert HA Hw; destruct A as [| A B | A B | B a0 a1 | a T f B |]; cbn [ty_ren]; intros HA Hw.
  - now apply ocompty_bool.
  - rewrite ocompty_pi in *; destruct HA as (_ & _ & H).
    split; [exact HD | split; [exact Hw | exact (ocompfam_ren _ _ _ _ _ Hxi H)]].
  - rewrite ocompty_sigma in *; destruct HA as (_ & _ & H).
    split; [exact HD | split; [exact Hw | exact (ocompfam_ren _ _ _ _ _ Hxi H)]].
  - rewrite ocompty_path in *; destruct HA as (_ & _ & H & H0 & H1).
    split; [exact HD | split; [exact Hw | split; [| split]]].
    + intros rho r; rewrite ty_dsubst_ren.
      exact (IH (ty_dsubst (dscons r rho) B) ltac:(size_tac) _ _ _ (ren_ok_dsubst rho _ _ _ Hxi)
               (wf_ctx_dsubst rho _ HD) (H rho r)).
    + rewrite <- ty_ren_dsubst1; exact (ocomp_ren _ _ _ _ _ Hxi HD H0).
    + rewrite <- ty_ren_dsubst1; exact (ocomp_ren _ _ _ _ _ Hxi HD H1).
  - rewrite ocompty_glue in *; destruct HA as (_ & _ & HB & HT).
    split; [exact HD | split; [exact Hw | split]].
    + intros rho; rewrite ty_dsubst_ren.
      exact (IH (ty_dsubst rho B) ltac:(size_tac) _ _ _ (ren_ok_dsubst rho _ _ _ Hxi)
               (wf_ctx_dsubst rho _ HD) (HB rho)).
    + intros rho Ha; destruct (HT rho Ha) as [HT1 Hf].
      rewrite !ty_dsubst_ren, tm_dsubst_ren; split.
      * exact (IH (ty_dsubst rho T) ltac:(size_tac) _ _ _ (ren_ok_dsubst rho _ _ _ Hxi)
                 (wf_ctx_dsubst rho _ HD) HT1).
      * rewrite <- ty_ren_equiv.
        exact (ocomp_ren _ _ _ _ _ (ren_ok_dsubst rho _ _ _ Hxi) (wf_ctx_dsubst rho _ HD) Hf).
  - now apply ocompty_s1.
Qed.

(** * Examples *)

(** [loop] at a variable stays computable after weakening by a
    variable of the circle. *)
Example ocomp_loop_weaken : ocomp [TS1] TS1 (tloop (dvar 0)).
Proof.
  exact (ocomp_ren S [] [TS1] TS1 _ (ren_ok_shift _ _) ltac:(repeat constructor) ocomp_loop).
Qed.
