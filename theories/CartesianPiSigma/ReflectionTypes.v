(** Reification of C1c's computable types: a computable type is
    judgmentally equal to a normal type of its own shape.

    Source: Written here, following C1b's Reflection.v (CartesianPaths),
    whose [reify_ty] this extends with Π and Σ, and Sterling and
    Angiuli, Normalization for Cubical Type Theory, LICS 2021, arXiv
    2101.11479v2, the normal types of Π, Σ and path types (Appendix C,
    Fig. 12, p. 22). Departure: the normal type is asked to have the
    shape of the given one, which C1b derives from the equality of the
    two (its [ty_eq_shape_of]); C1c's inversion of type equality
    compares the families of Π and Σ types only at typed arguments, so
    the shape is carried through the induction instead.

    System: CartesianPiSigma. Layer: semantic metatheory.
    Dependencies: CartesianPiSigma.Reflection, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianPiSigma Require Export Reflection.
Import ListNotations.

(** The domain and the family of a computable Π or Σ type, at the
    stage itself and under the domain's variable. *)
Lemma ocompfam_parts Gamma A B :
  wf_ctx [] Gamma -> wf_ty [] Gamma A -> ocompfam Gamma A B ->
  ocompty Gamma A /\ ocompty (A :: Gamma) B.
Proof.
  intros HG HwA HF.
  assert (HG0 : wf_ctx [] (dctx dvar Gamma)) by (rewrite dctx_id; exact HG).
  pose proof (ocompfam_stage _ _ _ dvar HF HG0) as H.
  rewrite dctx_id, !ty_dsubst_id in H; destruct H as (HA0 & _ & _).
  split; [exact HA0 |].
  pose proof (C_cons _ _ _ HG HwA) as HG1.
  assert (Hxi : ren_ok S (dctx dvar Gamma) (A :: Gamma))
    by (rewrite dctx_id; apply ren_ok_shift).
  pose proof (HF _ _ _ Hxi HG1) as H; rewrite !ty_dsubst_id in H;
    destruct H as (HA1 & HB1 & _).
  assert (Ht : has_ty [] (A :: Gamma) (var 0) (ty_ren S A))
    by (apply T_var; [exact HG1 | constructor]).
  pose proof (HB1 _ (reflect_var _ _ _ HA1 Ht)) as HB.
  rewrite ty_subst1_var0_shift in HB; exact HB.
Qed.

Theorem reify_ty Gamma A :
  ocompty Gamma A ->
  exists N, nfty N /\ shape_of N = shape_of A /\ ty_eq [] Gamma A N.
Proof.
  revert Gamma; induction A as [A IH] using ty_size_ind; intros Gamma HA.
  destruct (ocompty_wf _ _ HA) as [HG Hw].
  destruct A as [| A B | A B | B a0 a1].
  - exists TBool; split; [constructor | split; [reflexivity | now apply TE_refl]].
  - rewrite ocompty_pi in HA; destruct HA as (_ & _ & HF).
    destruct (wf_pi_inv _ _ _ _ Hw) as [HwA _].
    destruct (ocompfam_parts _ _ _ HG HwA HF) as [HA0 HB0].
    destruct (IH A ltac:(size_tac) _ HA0) as (N1 & HN1 & Hs1 & E1).
    destruct (IH B ltac:(size_tac) _ HB0) as (N2 & HN2 & Hs2 & E2).
    exists (TPi N1 N2); split; [now constructor |].
    split; [cbn; congruence | exact (TE_pi _ _ _ _ _ _ HwA E1 E2)].
  - rewrite ocompty_sigma in HA; destruct HA as (_ & _ & HF).
    destruct (wf_sigma_inv _ _ _ _ Hw) as [HwA _].
    destruct (ocompfam_parts _ _ _ HG HwA HF) as [HA0 HB0].
    destruct (IH A ltac:(size_tac) _ HA0) as (N1 & HN1 & Hs1 & E1).
    destruct (IH B ltac:(size_tac) _ HB0) as (N2 & HN2 & Hs2 & E2).
    exists (TSigma N1 N2); split; [now constructor |].
    split; [cbn; congruence | exact (TE_sigma _ _ _ _ _ _ HwA E1 E2)].
  - rewrite ocompty_path in HA; destruct HA as (_ & _ & HL & H0 & H1).
    pose proof (HL dshift (dvar 0)) as HB.
    rewrite ty_dsubst_dscons_shift, dctx_dshift in HB.
    destruct (IH B ltac:(size_tac) _ HB) as (N & HN & Hs & HBN).
    pose proof (HL dvar d0) as HB0; pose proof (HL dvar d1) as HB1.
    rewrite dctx_id in HB0, HB1.
    destruct (reify _ _ _ HB0 H0) as (v0 & Hv0 & Ha0).
    destruct (reify _ _ _ HB1 H1) as (v1 & Hv1 & Ha1).
    unfold ty_dsubst1 in Hv0, Hv1; rewrite shape_of_dsubst, <- Hs in Hv0, Hv1.
    exists (TPath N v0 v1); split; [now constructor |].
    split; [cbn; congruence | now apply TE_path].
Qed.

(** * Examples *)

Example reify_ty_bool : exists N, nfty N /\ ty_eq [] [] TBool N.
Proof.
  destruct (reify_ty _ _ ocompty_bool_empty) as (N & HN & _ & E); now exists N.
Qed.
