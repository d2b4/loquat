(** The semantic equations of Kan composition at Π, Σ and path types in
    C3's completeness model: [E_com_pi], [E_com_sigma] and
    [E_com_path]. A composition at one of these types evaluates as its
    right side with one fuel less (NbeKan.v's [ccof_com_pi],
    [ccof_com_sigma] and [ccof_com_path]), so the composition, related
    to itself by [T_com] (NbeSemCom.v), is related to its right side.
    As for [E_com_refl] and [E_com_tube], the equations take the
    premises of the composition's typing, with the line's validity at
    every substitution of dimensions ([ckv]).

    Source: Written here, following C2's NbeSemComTypes.v (CartesianGlue),
    unchanged; C2's file is written here, following Angiuli, Brunerie,
    Coquand, Harper, Hou and Licata, Syntax and models of Cartesian
    cubical type theory, MSCS 31 (2021), published version, §2.8 (p. 445),
    §2.9 (p. 446) and §2.10 (pp. 446–447), whose equations of [com] at Σ,
    Π and path types these are, read in the completeness model
    (NbeSemJudg.v); the proofs are C1c's NbeSemComTypes.v
    (CartesianPiSigma), unchanged. [E_com_glue] is in NbeSemComGlue.v.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeSemCom, CartesianCircle.Induction,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export NbeSemCom.
From Loquat.CartesianCircle Require Import Induction.
Import ListNotations.

(** * A composition and a term it unfolds to *)

(** A composition is equal to a term that it evaluates as, with less
    fuel, under every substitution. *)
Lemma csem_com_unfold phi Gamma A r r' a t b u :
  ckv (cshift_ctx phi) (dshift_ctx Gamma) A A ->
  csem_has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A ->
  csem_has_ty phi Gamma b (ty_dsubst1 r A) ->
  csem_tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A) ->
  (forall tau rho delta, cereg rho ->
     ccof (ceval (tm_subst tau (com A r r' a t b)) rho delta) (ceval (tm_subst tau u) rho delta)) ->
  csem_tm_eq phi Gamma (com A r r' a t b) u (ty_dsubst1 r' A).
Proof.
  intros K Ht Hb Htb U; destruct (csem_com _ _ _ _ r' _ _ _ K Ht Hb Htb) as (W & H).
  split; [exact W |]; intros delta tau rho tau' rho' Hs G G' E.
  exact (cper_r_ccof _ _ _ _ _ _ G (creg_eval _ _ _ G') (U _ _ _ G') (H _ _ _ _ _ Hs G G' E)).
Qed.

(** * The equations *)

Theorem csem_com_pi phi Gamma A B r r' a t b :
  ckv (cshift_ctx phi) (dshift_ctx Gamma) (TPi A B) (TPi A B) ->
  csem_has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t (TPi A B) ->
  csem_has_ty phi Gamma b (ty_dsubst1 r (TPi A B)) ->
  csem_tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r (TPi A B)) ->
  csem_tm_eq phi Gamma (com (TPi A B) r r' a t b) (com_pi A B r r' a t b) (ty_dsubst1 r' (TPi A B)).
Proof.
  intros K Ht Hb Htb; apply csem_com_unfold; [exact K | exact Ht | exact Hb | exact Htb |].
  intros tau rho delta G; rewrite tm_subst_com_pi; exact (ccof_com_pi _ _ _ _ _ _ _ _ _ G).
Qed.

Theorem csem_com_sigma phi Gamma A B r r' a t b :
  ckv (cshift_ctx phi) (dshift_ctx Gamma) (TSigma A B) (TSigma A B) ->
  csem_has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t (TSigma A B) ->
  csem_has_ty phi Gamma b (ty_dsubst1 r (TSigma A B)) ->
  csem_tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r (TSigma A B)) ->
  csem_tm_eq phi Gamma (com (TSigma A B) r r' a t b) (com_sigma A B r r' a t b)
    (ty_dsubst1 r' (TSigma A B)).
Proof.
  intros K Ht Hb Htb; apply csem_com_unfold; [exact K | exact Ht | exact Hb | exact Htb |].
  intros tau rho delta G; rewrite tm_subst_com_sigma; exact (ccof_com_sigma _ _ _ _ _ _ _ _ _ G).
Qed.

Theorem csem_com_path phi Gamma A a0 a1 r r' a t b :
  ckv (cshift_ctx phi) (dshift_ctx Gamma) (TPath A a0 a1) (TPath A a0 a1) ->
  csem_has_ty (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t (TPath A a0 a1) ->
  csem_has_ty phi Gamma b (ty_dsubst1 r (TPath A a0 a1)) ->
  csem_tm_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r (TPath A a0 a1)) ->
  csem_tm_eq phi Gamma (com (TPath A a0 a1) r r' a t b) (com_path A a0 a1 r r' a t b)
    (ty_dsubst1 r' (TPath A a0 a1)).
Proof.
  intros K Ht Hb Htb; apply csem_com_unfold; [exact K | exact Ht | exact Hb | exact Htb |].
  intros tau rho delta G; rewrite tm_subst_com_path; exact (ccof_com_path _ _ _ _ _ _ _ _ _ _ G).
Qed.
