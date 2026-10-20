(** Judgments at an instance by a unifier: under cofibrations that
    entail [x = θ(x)] for every dimension variable [x], a judgment made
    without hypotheses in the context's image under [θ] holds in the
    context itself.

    Source: Written here, for the normal systems of C1b
    (NormalSystems.v), which normalize a tube at the unifier of each
    equation of its cofibration and bring the result back under the
    equation; following Angiuli, Brunerie, Coquand, Harper, Hou
    (Favonia) and Licata, Syntax and models of Cartesian cubical type
    theory, MSCS 31, 2021, published version, §2.5 (equality
    reflection for dimensions, pp. 440–441), from which DimConv.v
    derives that a type equals its image under [θ]. The proof
    substitutes each variable for itself, typed through that equality
    (Substitution.v).

    System: CartesianPaths. Layer: syntactic metatheory.
    Dependencies: CartesianPaths.DimLaws, CartesianPaths.DimConv,
    CartesianPaths.Substitution, CartesianPaths.CofStability,
    CartesianInterval.Unify, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianPaths Require Export DimLaws DimConv Substitution CofStability.
Import ListNotations.

(** * Contexts *)

Lemma in_ctx_wf phi Gamma n A : wf_ctx phi Gamma -> in_ctx Gamma n A -> wf_ty phi Gamma A.
Proof.
  intros HG Hn; induction Hn as [Gamma A | Gamma A B n Hn IH];
    inversion HG; subst; apply wf_ty_weaken; auto.
Qed.

Lemma in_ctx_dsubst_inv sigma Gamma n B :
  in_ctx (dctx sigma Gamma) n B ->
  exists A, in_ctx Gamma n A /\ B = ty_dsubst sigma A.
Proof.
  revert n B; induction Gamma as [|C Gamma IH]; intros n B H;
    inversion H; subst.
  - exists (ty_ren S C); split; [apply in_here | symmetry; apply ty_dsubst_ren].
  - destruct (IH _ _ H4) as (A' & HA' & ->).
    exists (ty_ren S A'); split; [now constructor | symmetry; apply ty_dsubst_ren].
Qed.

(** Each variable of [Γ], at the image of its type under [θ]. *)
Lemma subst_ok_unifier psi theta Gamma :
  entails_unifier psi theta -> wf_ctx psi Gamma ->
  subst_ok psi var (dctx theta Gamma) Gamma.
Proof.
  intros Hth HG n B Hn; apply in_ctx_dsubst_inv in Hn as (A & HA & ->).
  rewrite ty_subst_id; apply T_conv with A; [now apply T_var |].
  apply ty_eq_dsubst_conv; [exact (in_ctx_wf _ _ _ _ HG HA) | exact Hth].
Qed.

Lemma cof_le_nil psi : cof_le psi [].
Proof. intros c []. Qed.

(** * Judgments *)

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
