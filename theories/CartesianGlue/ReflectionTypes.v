(** Reification of C2's computable types: a computable type is
    judgmentally equal to a normal type, whose shape is related to its
    own so that normal forms move along the relation.

    Source: Written here, following C1c's ReflectionTypes.v
    (CartesianPiSigma), whose proofs at [bool], Π, Σ and path types
    these restate for C2, and Sterling and Angiuli, Normalization for
    Cubical Type Theory, LICS 2021, arXiv 2101.11479v2, the normal Glue
    type (Fig. 7, p. 9) and its boundary (Appendix C, Fig. 12, p. 22).
    Departure from C1c's: the normal type of a Glue type whose
    cofibration holds is that of its [T], whose shape is not the Glue
    type's, so the normal type is asked for a shape below the given
    one ([shape_le]), from which normal forms move to it
    ([nf_shape_le]), where C1c's asks for the same shape. A normal Glue
    type keeps the given type's [T] and equivalence, as NormalForms.v
    leaves them.

    System: CartesianGlue. Layer: semantic metatheory.
    Dependencies: CartesianGlue.Reflection, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianGlue Require Export Reflection.
Import ListNotations.

(** * Shapes below a shape *)

(** [shape_le s s']: the shape [s'] with some of its Glue shapes whose
    cofibrations hold replaced by a shape below that of their [T]. *)
Inductive shape_le : shape -> shape -> Prop :=
| sle_bool : shape_le SBool SBool
| sle_pi s1 s2 s1' s2' :
    shape_le s1 s1' -> shape_le s2 s2' -> shape_le (SPi s1 s2) (SPi s1' s2')
| sle_sigma s1 s2 s1' s2' :
    shape_le s1 s1' -> shape_le s2 s2' -> shape_le (SSigma s1 s2) (SSigma s1' s2')
| sle_path s s' : shape_le s s' -> shape_le (SPath s) (SPath s')
| sle_glue a s1 s2 s2' : shape_le s2 s2' -> shape_le (SGlue a s1 s2) (SGlue a s1 s2')
| sle_glue_face a s s1 s2 : entails [] a -> shape_le s s1 -> shape_le s (SGlue a s1 s2).

Lemma shape_le_refl s : shape_le s s.
Proof. induction s; now constructor. Qed.

Lemma shape_le_dsubst sigma s s' :
  shape_le s s' -> shape_le (shape_dsubst sigma s) (shape_dsubst sigma s').
Proof.
  intros H; revert sigma; induction H; intros sigma; cbn [shape_dsubst];
    try (now constructor).
  apply sle_glue_face; [exact (entails_subst _ _ H sigma) | apply IHshape_le].
Qed.

(** Normal forms move down. *)
Theorem nf_shape_le s s' v : shape_le s s' -> nf_tm s' v -> nf_tm s v.
Proof.
  intros H; revert v; induction H; intros v Hv; inversion Hv; subst; try (now constructor; auto).
  - contradiction.
  - auto.
Qed.

(** * The domain and the family of a computable Π or Σ type, at the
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
  exists N, nfty N /\ shape_le (shape_of N) (shape_of A) /\ ty_eq [] Gamma A N.
Proof.
  revert Gamma; induction A as [A IH] using ty_size_ind; intros Gamma HA.
  destruct (ocompty_wf _ _ HA) as [HG Hw].
  destruct A as [| A B | A B | B a0 a1 | a T f B].
  - exists TBool; split; [constructor | split; [constructor | now apply TE_refl]].
  - rewrite ocompty_pi in HA; destruct HA as (_ & _ & HF).
    destruct (wf_pi_inv _ _ _ _ Hw) as [HwA _].
    destruct (ocompfam_parts _ _ _ HG HwA HF) as [HA0 HB0].
    destruct (IH A ltac:(size_tac) _ HA0) as (N1 & HN1 & Hs1 & E1).
    destruct (IH B ltac:(size_tac) _ HB0) as (N2 & HN2 & Hs2 & E2).
    exists (TPi N1 N2); split; [now constructor |].
    split; [now constructor | exact (TE_pi _ _ _ _ _ _ HwA E1 E2)].
  - rewrite ocompty_sigma in HA; destruct HA as (_ & _ & HF).
    destruct (wf_sigma_inv _ _ _ _ Hw) as [HwA _].
    destruct (ocompfam_parts _ _ _ HG HwA HF) as [HA0 HB0].
    destruct (IH A ltac:(size_tac) _ HA0) as (N1 & HN1 & Hs1 & E1).
    destruct (IH B ltac:(size_tac) _ HB0) as (N2 & HN2 & Hs2 & E2).
    exists (TSigma N1 N2); split; [now constructor |].
    split; [now constructor | exact (TE_sigma _ _ _ _ _ _ HwA E1 E2)].
  - rewrite ocompty_path in HA; destruct HA as (_ & _ & HL & H0 & H1).
    pose proof (HL dshift (dvar 0)) as HB.
    rewrite ty_dsubst_dscons_shift, dctx_dshift in HB.
    destruct (IH B ltac:(size_tac) _ HB) as (N & HN & Hs & HBN).
    pose proof (HL dvar d0) as HB0; pose proof (HL dvar d1) as HB1.
    rewrite dctx_id in HB0, HB1.
    destruct (reify _ _ _ HB0 H0) as (v0 & Hv0 & Ha0).
    destruct (reify _ _ _ HB1 H1) as (v1 & Hv1 & Ha1).
    rewrite shape_of_dsubst in Hv0, Hv1.
    apply (nf_shape_le _ _ _ (shape_le_dsubst (dscons d0 dvar) _ _ Hs)) in Hv0.
    apply (nf_shape_le _ _ _ (shape_le_dsubst (dscons d1 dvar) _ _ Hs)) in Hv1.
    rewrite <- shape_of_dsubst in Hv0, Hv1.
    exists (TPath N v0 v1); split; [now constructor |].
    split; [now constructor | now apply TE_path].
  - rewrite ocompty_glue in HA; destruct HA as (_ & Hw0 & HB & HT).
    destruct (wf_glue_inv _ _ _ _ _ _ Hw0) as (_ & HwT & Hf).
    destruct (Decision.entails_dec [] a) as [Ha | Ha].
    + destruct (HT dvar) as [HT0 _]; [now rewrite csubst_id |].
      rewrite dctx_id, ty_dsubst_id in HT0.
      destruct (IH T ltac:(size_tac) _ HT0) as (N & HN & Hs & E).
      exists N; split; [exact HN | split; [now apply sle_glue_face |]].
      apply TE_trans with T; [apply TE_glue_face; assumption | exact E].
    + pose proof (HB dvar) as HB0; rewrite dctx_id, ty_dsubst_id in HB0.
      destruct (IH B ltac:(size_tac) _ HB0) as (N & HN & Hs & E).
      assert (Haa : entails [a] a) by (apply E_hyp; now left).
      exists (TGlue a T f N); split; [now constructor | split; [now constructor |]].
      apply TE_glue; [exact Hw | exact Haa | exact Haa | now apply TE_refl
        | now apply Typing.E_refl | exact E].
Qed.

(** * Examples *)

Example reify_ty_bool : exists N, nfty N /\ ty_eq [] [] TBool N.
Proof.
  destruct (reify_ty _ _ ocompty_bool_empty) as (N & HN & _ & E); now exists N.
Qed.

(** A Glue type over [bool] on a cofibration that holds has the shape of
    [bool] below its own, so [true] is normal at it. *)
Example shape_le_glue_example :
  nf_tm (SGlue (ceq (dvar 0) (dvar 0)) SBool SBool) ttrue /\
  shape_le SBool (SGlue (ceq (dvar 0) (dvar 0)) SBool SBool).
Proof.
  split; [exact nf_glue_face_example |].
  apply sle_glue_face; [apply Entailment.E_refl | constructor].
Qed.
