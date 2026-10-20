(** The laws of substitution of dimensions in terms and contexts that
    the computability predicates for open terms use, and the stability
    of judgments without cofibration hypotheses under such a
    substitution.

    Source: Written here, following CartesianPaths_SNe's DimLaws.v
    (C1b-SNe), whose laws these restate for C1b's judgments, and
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
    Syntax and models of Cartesian cubical type theory, MSCS 31, 2021,
    published version, §2.3 (substitution of dimensions, p. 436).

    System: CartesianPaths. Layer: syntactic metatheory.
    Dependencies: CartesianPaths.Computability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPaths Require Export Computability.
Import ListNotations.

(** A context after a substitution of dimensions. *)
Notation dctx sigma Gamma := (map (ty_dsubst sigma) Gamma).

(** * Laws of substitution of dimensions *)

Lemma tm_dsubst_dup_dscons rho rho' r t :
  tm_dsubst (dscons r rho') (tm_dsubst (dup rho) t)
  = tm_dsubst (dscons r (fun m => dsubst rho' (rho m))) t.
Proof. rewrite tm_dsubst_comp; apply tm_dsubst_ext, dup_dscons. Qed.

Lemma tm_dsubst1_dup r rho t :
  tm_dsubst1 r (tm_dsubst (dup rho) t) = tm_dsubst (dscons r rho) t.
Proof.
  unfold tm_dsubst1; rewrite tm_dsubst_dup_dscons.
  apply tm_dsubst_ext; intros [|n]; simpl; [reflexivity | apply dsubst_id].
Qed.

(** A substitution after another, on a line: the line's variable goes
    to the image of its dimension term. *)
Lemma ty_dsubst_dscons_comp delta r rho B :
  ty_dsubst delta (ty_dsubst (dscons r rho) B)
  = ty_dsubst (dscons (dsubst delta r) (fun m => dsubst delta (rho m))) B.
Proof.
  rewrite ty_dsubst_comp; apply ty_dsubst_ext; intros [|n]; reflexivity.
Qed.

Lemma ty_dsubst_dscons_shift B : ty_dsubst (dscons (dvar 0) dshift) B = B.
Proof.
  rewrite <- (ty_dsubst_id B) at 2; apply ty_dsubst_ext; intros [|n]; reflexivity.
Qed.

Lemma ty_dsubst_dscons_dshift r rho A :
  ty_dsubst (dscons r rho) (ty_dshift A) = ty_dsubst rho A.
Proof. unfold ty_dshift; rewrite ty_dsubst_comp; now apply ty_dsubst_ext. Qed.

Lemma dctx_comp sigma tau Gamma :
  dctx tau (dctx sigma Gamma) = dctx (fun n => dsubst tau (sigma n)) Gamma.
Proof. rewrite map_map; apply map_ext; intros A; apply ty_dsubst_comp. Qed.

Lemma dctx_id Gamma : dctx dvar Gamma = Gamma.
Proof. rewrite <- (map_id Gamma) at 2; apply map_ext, ty_dsubst_id. Qed.

Lemma dctx_dscons_dshift r rho Gamma :
  dctx (dscons r rho) (dshift_ctx Gamma) = dctx rho Gamma.
Proof.
  unfold dshift_ctx; rewrite map_map; apply map_ext; intros A.
  apply ty_dsubst_dscons_dshift.
Qed.

Lemma dctx_dshift Gamma : dctx dshift Gamma = dshift_ctx Gamma.
Proof. reflexivity. Qed.

(** * Judgments without cofibration hypotheses *)

Corollary wf_ctx_dsubst sigma Gamma :
  wf_ctx [] Gamma -> wf_ctx [] (dctx sigma Gamma).
Proof. intros H; exact (proj1 judg_dsubst _ _ H sigma). Qed.

Corollary wf_ty_dsubst sigma Gamma A :
  wf_ty [] Gamma A -> wf_ty [] (dctx sigma Gamma) (ty_dsubst sigma A).
Proof. intros H; exact (proj1 (proj2 judg_dsubst) _ _ _ H sigma). Qed.

Corollary has_ty_dsubst sigma Gamma t A :
  has_ty [] Gamma t A ->
  has_ty [] (dctx sigma Gamma) (tm_dsubst sigma t) (ty_dsubst sigma A).
Proof. intros H; exact (proj1 (proj2 (proj2 judg_dsubst)) _ _ _ _ H sigma). Qed.

Corollary ty_eq_dsubst sigma Gamma A B :
  ty_eq [] Gamma A B ->
  ty_eq [] (dctx sigma Gamma) (ty_dsubst sigma A) (ty_dsubst sigma B).
Proof. intros H; exact (proj1 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ H sigma). Qed.

Corollary tm_eq_dsubst sigma Gamma t u A :
  tm_eq [] Gamma t u A ->
  tm_eq [] (dctx sigma Gamma) (tm_dsubst sigma t) (tm_dsubst sigma u)
    (ty_dsubst sigma A).
Proof.
  intros H; exact (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ H sigma).
Qed.
