(** C1b's gluing relation (Gluing.v, GluingReflection.v) under
    renaming of term variables: a term glued to a value in one context
    is glued, renamed, to the renamed value in any well-formed context
    that the renaming maps it into, and likewise for glued types, at
    one stage and at every stage. Evaluation reads the motive of [if]
    under a fresh term variable, with every value renamed past it
    (Evaluation.v), so the gluing fundamental lemma needs these.

    Source: Written here, following Hu, Jang and Pientka, Normalization
    by evaluation for modal dependent type theory, JFP 33, 2023,
    §7.3.1 (Lemma 7.1, monotonicity, p. 33), in the form of
    OpenComputability.v's [ocomp_weaken]. Departure from the paper: the
    gluing relation is Kripke over substitutions of dimensions only, so
    stability under renaming of term variables is proved here by
    induction on shapes, from the renaming of judgments (Renaming.v)
    and of readings (RenLaws.v).

    System: CartesianPaths. Layer: algorithms.
    Dependencies: CartesianPaths.Gluing, CartesianPaths.GluingReflection,
    CartesianPaths.Renaming, CartesianPaths.CtxConv,
    CartesianPaths.RenLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPaths Require Import Gluing GluingReflection Renaming
  CtxConv RenLaws.
Import ListNotations.

Lemma ren_ok_dctx xi Gamma Delta sigma :
  ren_ok xi Gamma Delta -> ren_ok xi (dctx sigma Gamma) (dctx sigma Delta).
Proof.
  intros H n B Hn; destruct (in_ctx_dsubst_inv _ _ _ _ Hn) as [A [HA ->]].
  rewrite <- ty_dsubst_ren; apply (in_ctx_dsubst sigma), H, HA.
Qed.

Lemma has_ty_ren xi Gamma Delta t A :
  ren_ok xi Gamma Delta -> wf_ctx [] Delta -> has_ty [] Gamma t A ->
  has_ty [] Delta (tm_ren xi t) (ty_ren xi A).
Proof. intros Hxi HD H; exact (proj1 (proj2 (proj2 judg_ren)) _ _ _ _ H _ _ Hxi HD). Qed.

Lemma tm_eq_ren xi Gamma Delta t u A :
  ren_ok xi Gamma Delta -> wf_ctx [] Delta -> tm_eq [] Gamma t u A ->
  tm_eq [] Delta (tm_ren xi t) (tm_ren xi u) (ty_ren xi A).
Proof.
  intros Hxi HD H; exact (proj2 (proj2 (proj2 (proj2 judg_ren))) _ _ _ _ _ H _ _ Hxi HD).
Qed.

(** * Terms *)

(** At one stage. *)
Theorem rglue_ren xi Gamma Delta s A u a :
  ren_ok xi Gamma Delta -> wf_ctx [] Delta -> rglue s Gamma A u a ->
  rglue s Delta (ty_ren xi A) (tm_ren xi u) (rd_ren xi a).
Proof.
  intros Hxi HD; revert A u a; induction s as [| s IH]; intros [| B a0 a1] u a;
    simpl; try easy; intros [Hu H]; split.
  - exact (has_ty_ren _ _ _ _ _ Hxi HD Hu).
  - rewrite rnf_ren; exact (tm_eq_ren _ _ _ _ _ _ Hxi HD H).
  - exact (has_ty_ren _ _ _ _ _ Hxi HD Hu).
  - intros r; rewrite <- ty_ren_dsubst1, <- rapp_ren; exact (IH _ _ _ (H r)).
Qed.

(** At every stage. *)
Theorem glue_ren xi Gamma Delta s A u v :
  ren_ok xi Gamma Delta -> wf_ctx [] Delta -> glue s Gamma A u v ->
  glue s Delta (ty_ren xi A) (tm_ren xi u) (vren xi v).
Proof.
  revert Gamma Delta A u v; induction s as [| s IH]; intros Gamma Delta [| B a0 a1] u v
    Hxi HD; simpl; try easy; intros [Hu H]; split.
  - exact (has_ty_ren _ _ _ _ _ Hxi HD Hu).
  - intros rho; unfold vren; rewrite rnf_ren, tm_dsubst_ren.
    exact (tm_eq_ren _ _ _ _ _ _ (ren_ok_dctx _ _ _ rho Hxi) (wf_ctx_dsubst rho _ HD)
      (H rho)).
  - exact (has_ty_ren _ _ _ _ _ Hxi HD Hu).
  - intros rho r; rewrite ty_dsubst_ren, tm_dsubst_ren.
    eapply glue_req; [exact (IH _ _ _ _ _ (ren_ok_dctx _ _ _ rho Hxi)
      (wf_ctx_dsubst rho _ HD) (H rho r)) |].
    intros sigma; unfold vren; rewrite rapp_ren; apply req_refl.
Qed.

(** * Types *)

Theorem rglue_ty_ren xi Gamma Delta s A T :
  ren_ok xi Gamma Delta -> wf_ctx [] Delta -> rglue_ty s Gamma A T ->
  rglue_ty s Delta (ty_ren xi A) (rty_ren xi T).
Proof.
  intros Hxi HD; revert A T; induction s as [| s IH]; intros [| B a0 a1] [| L e0 e1];
    simpl; try easy; intros (HL & H0 & H1); repeat split.
  - intros r; rewrite <- ty_ren_dsubst1; exact (IH _ _ (HL r)).
  - rewrite <- ty_ren_dsubst1; exact (rglue_ren _ _ _ _ _ _ _ Hxi HD H0).
  - rewrite <- ty_ren_dsubst1; exact (rglue_ren _ _ _ _ _ _ _ Hxi HD H1).
Qed.

Theorem glue_ty_ren xi Gamma Delta s A T :
  ren_ok xi Gamma Delta -> wf_ctx [] Delta -> glue_ty s Gamma A T ->
  glue_ty s Delta (ty_ren xi A) (tren xi T).
Proof.
  intros Hxi HD [HA HT]; split.
  - exact (proj1 (proj2 judg_ren) _ _ _ HA _ _ Hxi HD).
  - intros tau; unfold tren; rewrite ty_dsubst_ren.
    exact (rglue_ty_ren _ _ _ _ _ _ (ren_ok_dctx _ _ _ tau Hxi) (wf_ctx_dsubst tau _ HD)
      (HT tau)).
Qed.
