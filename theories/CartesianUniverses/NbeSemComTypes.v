(** The semantic equations of Kan composition at Π, Σ and path types and
    at the universes in C4's completeness model (C4's Norm, parts
    (n3d8g7d4) and (n3d8h6), docs/plans/c4-norm.md): [E_com_pi],
    [E_com_sigma], [E_com_path] and [E_com_U]. A composition at one of
    these types evaluates as its right side with one fuel less
    (NbeKan.v's [ccof_com_pi], [ccof_com_sigma] and [ccof_com_path], and
    [ccof_com_u] here), so the composition, related
    to itself by [T_com] (NbeSemCom.v), is related to its right side.
    As for [E_com_refl] and [E_com_tube], the equations take the
    premises of the composition's typing, with the line's validity at
    every substitution of dimensions ([ckv]), and the hypothesis of
    [ckan_line_ckv] (NbeKanLineAll.v), which the fundamental lemma,
    part (n3d8h), discharges.

    Source: Written here, following C3's NbeSemComTypes.v
    (CartesianCircle), with the hypotheses of [ckan_line_ckv] as
    premises; C3's file follows C2's, written here after Angiuli,
    Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax and
    models of Cartesian cubical type theory, Mathematical Structures in
    Computer Science 31, 2021, published version, §2.8 (p. 445), §2.9
    (p. 446) and §2.10 (p. 447), whose equations of [com] at Π, Σ and
    path types these are, read in the completeness model (NbeSemJudg.v).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeSemCom, CartesianUniverses.NbeKan,
    CartesianUniverses.ComLaws, CartesianUniverses.ComU, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export NbeSemCom.
From Loquat.CartesianUniverses Require Import NbeKan ComLaws ComU.
Import ListNotations.

(** * A composition and a term it unfolds to *)

(** A composition is equal to a term that it evaluates as, with less
    fuel, under every substitution. *)
Lemma csem_com_unfold phi Gamma A r r' a t b u :
  (forall j rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta) ->
  ckv (cshift_ctx phi) (dshift_ctx Gamma) A A ->
  csem_has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A ->
  csem_has_ty phi Gamma b (ty_dsubst1 r A) ->
  csem_tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A) ->
  (forall tau rho delta, cereg rho ->
     ccof (ceval (tm_subst tau (com A r r' a t b)) rho delta) (ceval (tm_subst tau u) rho delta)) ->
  csem_tm_eq phi Gamma (com A r r' a t b) u (ty_dsubst1 r' A).
Proof.
  intros HC K Ht Hb Htb U; destruct (csem_com _ _ _ r r' _ _ _ HC K Ht Hb Htb) as (W & H).
  split; [exact W |]; intros delta tau rho tau' rho' Hs G G' E.
  exact (cper_r_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G') (U _ _ _ G') (H _ _ _ _ _ Hs G G' E)).
Qed.

(** * The equations *)

(** A composition at a universe evaluates as [com_u] with one fuel less
    (Evaluation.v). *)
Lemma ccof_com_u l r r' a t b rho delta : cereg rho ->
  ccof (ceval (com (TU l) r r' a t b) rho delta) (ceval (com_u r r' a t b) rho delta).
Proof. intros G; apply ccof_unfold; [exact G | intros; reflexivity]. Qed.

Theorem csem_com_univ phi Gamma l r r' a t b :
  (forall j rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta) ->
  ckv (cshift_ctx phi) (dshift_ctx Gamma) (TU l) (TU l) ->
  csem_has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t (TU l) ->
  csem_has_ty phi Gamma b (ty_dsubst1 r (TU l)) ->
  csem_tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r (TU l)) ->
  csem_tm_eq phi Gamma (com (TU l) r r' a t b) (com_u r r' a t b) (ty_dsubst1 r' (TU l)).
Proof.
  intros HC K Ht Hb Htb; apply csem_com_unfold; [exact HC | exact K | exact Ht | exact Hb
    | exact Htb |].
  intros tau rho delta G; rewrite tm_subst_com_u; exact (ccof_com_u _ _ _ _ _ _ _ _ G).
Qed.

Theorem csem_com_pi phi Gamma A B r r' a t b :
  (forall j rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta) ->
  ckv (cshift_ctx phi) (dshift_ctx Gamma) (TPi A B) (TPi A B) ->
  csem_has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t (TPi A B) ->
  csem_has_ty phi Gamma b (ty_dsubst1 r (TPi A B)) ->
  csem_tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r (TPi A B)) ->
  csem_tm_eq phi Gamma (com (TPi A B) r r' a t b) (com_pi A B r r' a t b) (ty_dsubst1 r' (TPi A B)).
Proof.
  intros HC K Ht Hb Htb; apply csem_com_unfold; [exact HC | exact K | exact Ht | exact Hb
    | exact Htb |].
  intros tau rho delta G; rewrite tm_subst_com_pi; exact (ccof_com_pi _ _ _ _ _ _ _ _ _ G).
Qed.

Theorem csem_com_sigma phi Gamma A B r r' a t b :
  (forall j rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta) ->
  ckv (cshift_ctx phi) (dshift_ctx Gamma) (TSigma A B) (TSigma A B) ->
  csem_has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t (TSigma A B) ->
  csem_has_ty phi Gamma b (ty_dsubst1 r (TSigma A B)) ->
  csem_tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r (TSigma A B)) ->
  csem_tm_eq phi Gamma (com (TSigma A B) r r' a t b) (com_sigma A B r r' a t b)
    (ty_dsubst1 r' (TSigma A B)).
Proof.
  intros HC K Ht Hb Htb; apply csem_com_unfold; [exact HC | exact K | exact Ht | exact Hb
    | exact Htb |].
  intros tau rho delta G; rewrite tm_subst_com_sigma; exact (ccof_com_sigma _ _ _ _ _ _ _ _ _ G).
Qed.

Theorem csem_com_path phi Gamma A a0 a1 r r' a t b :
  (forall j rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta) ->
  ckv (cshift_ctx phi) (dshift_ctx Gamma) (TPath A a0 a1) (TPath A a0 a1) ->
  csem_has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t (TPath A a0 a1) ->
  csem_has_ty phi Gamma b (ty_dsubst1 r (TPath A a0 a1)) ->
  csem_tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r (TPath A a0 a1)) ->
  csem_tm_eq phi Gamma (com (TPath A a0 a1) r r' a t b) (com_path A a0 a1 r r' a t b)
    (ty_dsubst1 r' (TPath A a0 a1)).
Proof.
  intros HC K Ht Hb Htb; apply csem_com_unfold; [exact HC | exact K | exact Ht | exact Hb
    | exact Htb |].
  intros tau rho delta G; rewrite tm_subst_com_path; exact (ccof_com_path _ _ _ _ _ _ _ _ _ _ G).
Qed.
