(** Decision of judgmental equality in C1b, under no cofibration
    hypotheses: a well-typed term is judgmentally equal to its normal
    form, as computed by normalization by evaluation (Evaluation.v),
    and so is a well-formed type; two well-typed terms are equal
    exactly when their normal forms are the same term, which is
    decidable.

    Source: Written here, following Hu, Jang and Pientka, Normalization
    by evaluation for modal dependent type theory, JFP 33, 2023, §7.5
    (Theorem 7.5, soundness, p. 36): soundness reads the gluing
    fundamental lemma (GluingFundamental.v) at the context's
    environment of reflected variables, and reifies; and Sterling and
    Angiuli, Normalization for Cubical Type Theory, LICS 2021, arXiv
    2101.11479v2, Corollary 47 (decidability of equality), p. 12, with
    completeness from NbeCompleteness.v.

    System: CartesianPaths. Layer: algorithms.
    Dependencies: CartesianPaths.GluingFundamental,
    CartesianPaths.NbeCompleteness, CartesianPaths.SyntaxDec,
    CartesianPaths.Gluing, CartesianPaths.GluingReflection,
    CartesianPaths.Examples, CartesianPaths.Normalization, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPaths Require Export GluingFundamental NbeCompleteness SyntaxDec.
From Loquat.CartesianPaths Require Import Gluing GluingReflection Examples.
From Loquat.CartesianPaths Require Normalization.
Import ListNotations.

(** * The identity at the environment of a context *)

Lemma glue_env_id Gamma :
  wf_ctx [] Gamma -> glue_env [] Gamma Gamma var (env Gamma (fun n => n)) dvar.
Proof.
  intros HG; apply (glue_env_env _ HG _ _ HG).
  intros n A Hn; rewrite ty_ren_as_subst, ty_subst_id; exact Hn.
Qed.

(** * Soundness *)

Theorem norm_sound Gamma t A : has_ty [] Gamma t A -> tm_eq [] Gamma t (norm Gamma A t) A.
Proof.
  intros H; pose proof (Normalization.has_ty_wf_ctx _ _ _ _ H) as HG.
  pose proof (proj1 (proj2 (proj2 glue_fundamental)) _ _ _ _ H _ _ _ _ (glue_env_id _ HG))
    as G.
  rewrite ty_dsubst_id, tm_dsubst_id, ty_subst_id, tm_subst_id in G.
  exact (glue_reify _ _ _ _ _ G).
Qed.

Theorem normty_sound Gamma A : wf_ty [] Gamma A -> ty_eq [] Gamma A (normty Gamma A).
Proof.
  intros H; pose proof (proj1 (proj2 Normalization.judg_wf_ctx) _ _ _ H) as HG.
  pose proof (proj1 (proj2 glue_fundamental) _ _ _ H _ _ _ _ (glue_env_id _ HG)) as G.
  rewrite ty_dsubst_id, ty_subst_id in G.
  exact (glue_ty_reify _ _ _ _ G).
Qed.

(** * Decision of equality *)

Theorem tm_eq_norm Gamma t u A :
  has_ty [] Gamma t A -> has_ty [] Gamma u A ->
  tm_eq [] Gamma t u A <-> norm Gamma A t = norm Gamma A u.
Proof.
  intros Ht Hu; split; [apply nbe_complete |]; intros E.
  eapply E_trans; [apply norm_sound, Ht |]; rewrite E; apply E_sym, norm_sound, Hu.
Qed.

Theorem ty_eq_normty Gamma A B :
  wf_ty [] Gamma A -> wf_ty [] Gamma B ->
  ty_eq [] Gamma A B <-> normty Gamma A = normty Gamma B.
Proof.
  intros HA HB; split; [apply nbe_complete_ty |]; intros E.
  eapply TE_trans; [apply normty_sound, HA |]; rewrite E; apply TE_sym, normty_sound, HB.
Qed.

Theorem tm_eq_dec Gamma t u A :
  has_ty [] Gamma t A -> has_ty [] Gamma u A ->
  {tm_eq [] Gamma t u A} + {~ tm_eq [] Gamma t u A}.
Proof.
  intros Ht Hu; destruct (tm_dec (norm Gamma A t) (norm Gamma A u)) as [E | E];
    [left | right]; rewrite (tm_eq_norm _ _ _ _ Ht Hu); exact E.
Defined. (* computes: a decider, run by reduction *)

Theorem ty_eq_dec Gamma A B :
  wf_ty [] Gamma A -> wf_ty [] Gamma B -> {ty_eq [] Gamma A B} + {~ ty_eq [] Gamma A B}.
Proof.
  intros HA HB; destruct (ty_dec (normty Gamma A) (normty Gamma B)) as [E | E];
    [left | right]; rewrite (ty_eq_normty _ _ _ HA HB); exact E.
Defined. (* computes: a decider, run by reduction *)

(** * Examples *)

(** Coercion in [bool] from [0] to [1] is the identity on [true], as
    their normal forms show. *)
Example coe_true_norm : tm_eq [] [] (coe TBool d0 d1 ttrue) ttrue TBool.
Proof. apply tm_eq_norm; [exact coe_true_typed | apply true_closed | reflexivity]. Qed.

(** At [x], a variable [p : Path bool true true] is not [true]: its
    normal form is the neutral [p x]. *)
Example papp_var_not_true : ~ tm_eq [] ctx_p (papp (var 0) (dvar 0)) ttrue TBool.
Proof.
  assert (HG : wf_ctx [] ctx_p) by exact (C_cons _ _ _ (C_nil _) ty_path_true).
  rewrite tm_eq_norm; [discriminate | | apply T_true, HG].
  apply (T_papp _ _ TBool ttrue ttrue), T_var; [exact HG | constructor].
Qed.
