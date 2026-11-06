(** C4's fundamental lemma (NbeFundamental.v) read without cofibration
    hypotheses at the identity substitution of dimensions: each judgment
    holds in its semantic judgment (NbeSemJudg.v), and an equality of
    terms or types relates them in the model at the environment of the
    context, each variable itself.

    Source: Written here, stating once what a review of section 7 found
    restated in GluingTie.v, NfOfNbe.v, NbeDistinct.v and NbeCompleteness.v.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeFundamental,
    CartesianUniverses.NbeSemComplete, CartesianUniverses.Typing,
    CartesianUniverses.ContextLaws, CartesianUniverses.SyntaxLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export NbeFundamental.
From Loquat.CartesianUniverses Require Import NbeSemComplete Typing ContextLaws SyntaxLaws.
Import ListNotations.

(** * The semantic judgments *)

Lemma csem_of_ty_eq Gamma A B : ty_eq [] Gamma A B -> csem_ty_eq [] Gamma A B.
Proof.
  intros H.
  pose proof (proj1 (proj1 (proj2 (proj2 (proj2 cfundamental))) _ _ _ _ H) dvar) as Hs.
  rewrite dctx_id, !ty_dsubst_id in Hs; exact Hs.
Qed.

Lemma csem_of_tm_eq Gamma t u A : tm_eq [] Gamma t u A -> csem_tm_eq [] Gamma t u A.
Proof.
  intros H.
  pose proof (proj1 (proj2 (proj2 (proj2 (proj2 cfundamental))) _ _ _ _ _ H) dvar) as Hs.
  rewrite dctx_id, !tm_dsubst_id, ty_dsubst_id in Hs; exact Hs.
Qed.

Lemma csem_of_wf Gamma A : wf_ty [] Gamma A -> csem_wf_ty [] Gamma A.
Proof. intros H; exact (csem_of_ty_eq _ _ _ (TE_refl _ _ _ H)). Qed.

Lemma csem_of_has Gamma t A : has_ty [] Gamma t A -> csem_has_ty [] Gamma t A.
Proof. intros H; exact (csem_of_tm_eq _ _ _ _ (E_refl _ _ _ _ H)). Qed.

(** * The model at a context's environment *)

(** The environment of a context, each variable itself. *)
Notation cenv_id Gamma := (cenv_ctx Gamma (fun k => k)).

Lemma csem_at_env Gamma t u A : tm_eq [] Gamma t u A ->
  cper A (cenv_id Gamma) dvar (ceval t (cenv_id Gamma) dvar) (ceval u (cenv_id Gamma) dvar).
Proof.
  intros H.
  pose proof (csem_of_tm_eq _ _ _ _ H) as Hs.
  pose proof (cereg_cenv_ctx Gamma (fun k => k)) as Gr.
  pose proof (csub_per_env _ (csem_ctx_csctx _ _ _ (proj1 (proj1 Hs)) (Instances.sat_nil dvar))) as E.
  pose proof (proj2 Hs _ _ _ _ _ (Instances.sat_nil dvar) Gr Gr E) as P.
  rewrite ty_subst_id, !tm_subst_id in P; exact P.
Qed.

Lemma cteq_at_env Gamma A B : ty_eq [] Gamma A B ->
  exists l, cteq l A (cenv_id Gamma) dvar B (cenv_id Gamma) dvar.
Proof.
  intros H; destruct (csem_of_ty_eq _ _ _ H) as (HG & l & Hl).
  pose proof (cereg_cenv_ctx Gamma (fun k => k)) as Gr.
  pose proof (Hl _ _ _ _ _ (Instances.sat_nil dvar) Gr Gr (csub_per_env _ (csem_ctx_csctx _ _ _ HG (Instances.sat_nil dvar)))) as D.
  rewrite !ty_subst_id in D; exists l; exact D.
Qed.
