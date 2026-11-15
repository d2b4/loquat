(** C5's fundamental lemma (NbeFundamental.v) read at the identity
    substitution of dimensions: each judgment holds in its semantic
    judgment (NbeSemJudg.v), and, without cofibration hypotheses, an
    equality of terms or types relates them in the model at the
    environment of the context, each variable itself. Part (n4b) of
    C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbeFundamentalEnv.v
    (CartesianUniverses). Departure: C5's empty list of hypotheses
    holds at a stage by NbeSat.v's [csat_nil].

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export NbeFundamental.
From Loquat.CartesianTarget Require Import NbeSemComplete Typing.
Import ListNotations.

(** * The semantic judgments *)

(** A valid context, by the model's fundamental lemma. *)
Lemma csem_ctx_of phi Gamma : wf_ctx phi Gamma -> csem_ctx phi Gamma.
Proof.
  intros H; pose proof (cvctx_csem _ _ (proj1 cfundamental _ _ H) dvar) as P.
  rewrite dctx_id, map_csubst_id in P; exact P.
Qed.

Lemma csem_ty_eq_of phi Gamma A B : ty_eq phi Gamma A B -> csem_ty_eq phi Gamma A B.
Proof.
  intros H; pose proof (proj1 (proj1 (proj2 (proj2 (proj2 cfundamental))) _ _ _ _ H) dvar) as P.
  rewrite dctx_id, map_csubst_id, !ty_dsubst_id in P; exact P.
Qed.

Lemma csem_tm_eq_of phi Gamma t u A : tm_eq phi Gamma t u A -> csem_tm_eq phi Gamma t u A.
Proof.
  intros H; pose proof (proj1 (proj2 (proj2 (proj2 (proj2 cfundamental))) _ _ _ _ _ H) dvar) as P.
  rewrite dctx_id, map_csubst_id, !tm_dsubst_id, ty_dsubst_id in P; exact P.
Qed.

Lemma csem_of_wf Gamma A : wf_ty [] Gamma A -> csem_wf_ty [] Gamma A.
Proof. intros H; exact (csem_ty_eq_of _ _ _ _ (TE_refl _ _ _ H)). Qed.

Lemma csem_of_has Gamma t A : has_ty [] Gamma t A -> csem_has_ty [] Gamma t A.
Proof. intros H; exact (csem_tm_eq_of _ _ _ _ _ (E_refl _ _ _ _ H)). Qed.

(** * The model at a context's environment *)

(** The environment of a context, each variable itself. *)
Notation cenv_id Gamma := (cenv_ctx Gamma (fun k => k)).

Lemma csem_at_env Gamma t u A : tm_eq [] Gamma t u A ->
  cper A (cenv_id Gamma) dvar (ceval t (cenv_id Gamma) dvar) (ceval u (cenv_id Gamma) dvar).
Proof.
  intros H.
  pose proof (csem_tm_eq_of _ _ _ _ _ H) as Hs.
  pose proof (cereg_cenv_ctx Gamma (fun k => k)) as Gr.
  pose proof (csub_per_env _ (csem_ctx_csctx _ _ _ (proj1 (proj1 Hs)) (csat_nil dvar))) as E.
  pose proof (proj2 Hs _ _ _ _ _ (csat_nil dvar) Gr Gr E) as P.
  rewrite ty_subst_id, !tm_subst_id in P; exact P.
Qed.

Lemma cteq_at_env Gamma A B : ty_eq [] Gamma A B ->
  exists l, cteq l A (cenv_id Gamma) dvar B (cenv_id Gamma) dvar.
Proof.
  intros H; destruct (csem_ty_eq_of _ _ _ _ H) as (HG & l & Hl).
  pose proof (cereg_cenv_ctx Gamma (fun k => k)) as Gr.
  pose proof (Hl _ _ _ _ _ (csat_nil dvar) Gr Gr (csub_per_env _ (csem_ctx_csctx _ _ _ HG (csat_nil dvar)))) as D.
  rewrite !ty_subst_id in D; exists l; exact D.
Qed.
