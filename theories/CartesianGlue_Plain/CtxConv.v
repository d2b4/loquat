(** Judgments of C2-Plain at an instance by a unifier: under
    cofibrations that entail [x = θ(x)] for every dimension variable
    [x], a judgment made without hypotheses in the context's image
    under [θ] holds in the context itself. Part (r1) of the experiment
    "Uniqueness of (a′)'s normal forms on C2-Plain"
    (docs/experiments/plainness-uniqueness.md).

    Source: Written here, following C2's CtxConv.v (CartesianGlue),
    whose statements hold unchanged over C2-Plain's judgments: each
    variable is substituted for itself, typed through the equality of
    its type with its image (DimConv.v).

    System: CartesianGlue_Plain. Layer: syntactic metatheory.
    Dependencies: CartesianGlue_Plain.DimConv,
    CartesianGlue_Plain.Substitution, CartesianGlue_Plain.Stability,
    CartesianGlue_Plain.Inversion, CartesianGlue.ContextLaws,
    CartesianGlue.SubstLaws, CartesianInterval.Unify, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianGlue_Plain Require Export DimConv Substitution.
From Loquat.CartesianGlue_Plain Require Import Stability Inversion.
From Loquat.CartesianGlue Require Import ContextLaws SubstLaws.
Import ListNotations.

(** Each variable of [Γ], at the image of its type under [θ]. *)
Lemma subst_ok_unifier psi theta Gamma :
  entails_unifier psi theta -> wf_ctx psi Gamma ->
  subst_ok psi var (dctx theta Gamma) Gamma.
Proof.
  intros Hth HG n B Hn; apply in_ctx_dsubst_inv in Hn as (A & HA & ->).
  rewrite ty_subst_id; apply T_conv with A; [now apply T_var |].
  exact (ty_eq_dsubst_conv _ _ _ _ (in_ctx_wf _ _ _ _ HG HA) Hth).
Qed.

Theorem has_ty_unifier psi theta Gamma t A :
  entails_unifier psi theta -> wf_ctx psi Gamma ->
  has_ty [] (dctx theta Gamma) t A -> has_ty psi Gamma t A.
Proof.
  intros Hth HG H.
  pose proof (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ H psi (cof_le_nil psi)) as Hp.
  pose proof (proj1 (proj2 (proj2 judg_subst)) _ _ _ _ Hp _ _
                (subst_ok_unifier _ _ _ Hth HG) HG) as H'.
  now rewrite tm_subst_id, ty_subst_id in H'.
Qed.

Theorem ty_eq_unifier psi theta Gamma A B :
  entails_unifier psi theta -> wf_ctx psi Gamma ->
  ty_eq [] (dctx theta Gamma) A B -> ty_eq psi Gamma A B.
Proof.
  intros Hth HG H.
  pose proof (proj1 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ H psi (cof_le_nil psi)) as Hp.
  pose proof (proj1 (proj2 (proj2 (proj2 judg_subst))) _ _ _ _ Hp _ _
                (subst_ok_unifier _ _ _ Hth HG) HG) as H'.
  now rewrite !ty_subst_id in H'.
Qed.

Theorem tm_eq_unifier psi theta Gamma t u A :
  entails_unifier psi theta -> wf_ctx psi Gamma ->
  tm_eq [] (dctx theta Gamma) t u A -> tm_eq psi Gamma t u A.
Proof.
  intros Hth HG H.
  pose proof (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _ H psi (cof_le_nil psi)) as Hp.
  pose proof (proj2 (proj2 (proj2 (proj2 judg_subst))) _ _ _ _ _ Hp _ _
                (subst_ok_unifier _ _ _ Hth HG) HG) as H'.
  now rewrite !tm_subst_id, ty_subst_id in H'.
Qed.

(** * Examples *)

(** [true] at [bool] in the empty context, carried back under any
    cofibrations along the identity unifier. *)
Example has_ty_unifier_true psi : has_ty psi [] ttrue TBool.
Proof.
  apply (has_ty_unifier psi dvar); [intros k; apply Entailment.E_refl | apply C_nil |].
  apply T_true, C_nil.
Qed.
