(** Inversion of the well-formedness of C4's types, and one
    substitution of a term into a well-formed type and into an
    equality of types: a well-formed Π, Σ, path or Glue type has
    well-formed parts.

    Source: Written here, following the first two sections of C3's
    [Injectivity.v] (CartesianCircle), whose statements and proofs hold
    unchanged over C4's judgments. C3's inversion of equal types, the
    rest of that file, is not restated: in C4 [TE_El] equates [TEl a]
    and [TEl a'] for codes equal in [TU l], and the decodings of codes
    equate [TEl] with every head, so two types of different heads may
    be equal, and C3's syntactic view does not apply (backlog,
    2026-10-22, the plan for C4's Norm).

    System: CartesianUniverses. Layer: syntactic metatheory.
    Dependencies: CartesianUniverses.EquivTyping, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export EquivTyping.
Import ListNotations.

(** * One substitution *)

Lemma wf_ty_subst1 phi Gamma A B v :
  wf_ctx phi Gamma -> wf_ty phi (A :: Gamma) B -> has_ty phi Gamma v A ->
  wf_ty phi Gamma (ty_subst1 v B).
Proof.
  intros HG HB Hv.
  exact (proj1 (proj2 judg_subst) _ _ _ HB _ _ (subst_ok_one _ _ _ _ HG Hv) HG).
Qed.

Lemma ty_eq_subst1 phi Gamma A B B' v :
  wf_ctx phi Gamma -> ty_eq phi (A :: Gamma) B B' -> has_ty phi Gamma v A ->
  ty_eq phi Gamma (ty_subst1 v B) (ty_subst1 v B').
Proof.
  intros HG HB Hv.
  exact (proj1 (proj2 (proj2 (proj2 judg_subst))) _ _ _ _ HB _ _
    (subst_ok_one _ _ _ _ HG Hv) HG).
Qed.

(** * Inversion of well-formedness *)

Lemma wf_pi_inv phi Gamma A B :
  wf_ty phi Gamma (TPi A B) -> wf_ty phi Gamma A /\ wf_ty phi (A :: Gamma) B.
Proof. intros H; inversion H; subst; auto. Qed.

Lemma wf_sigma_inv phi Gamma A B :
  wf_ty phi Gamma (TSigma A B) -> wf_ty phi Gamma A /\ wf_ty phi (A :: Gamma) B.
Proof. intros H; inversion H; subst; auto. Qed.

Lemma wf_path_inv phi Gamma A a0 a1 :
  wf_ty phi Gamma (TPath A a0 a1) ->
  wf_ty (cshift_ctx phi) (dshift_ctx Gamma) A /\
  has_ty phi Gamma a0 (ty_dsubst1 d0 A) /\ has_ty phi Gamma a1 (ty_dsubst1 d1 A).
Proof. intros H; inversion H; subst; auto. Qed.

Lemma wf_glue_inv phi Gamma a T f B :
  wf_ty phi Gamma (TGlue a T f B) ->
  wf_ty phi Gamma B /\ wf_ty (a :: phi) Gamma T /\ has_ty (a :: phi) Gamma f (equiv T B).
Proof. intros H; inversion H; subst; auto. Qed.
