(** Computability of the introductions of Σ and path types of C3 for
    open terms, from their parts: a pair of computable terms, the
    second at the family's instance at the first, is computable in a
    computable Σ type; and an abstraction of a dimension whose body is
    computable, with its line, at every stage and every dimension term
    is computable, in a path type that is then computable. Used by the
    fibers of equivalences (OpenFiber.v).

    Source: Written here, following C2's OpenIntro.v (CartesianGlue),
    and through it C1c's OpenIntro.v (CartesianPiSigma), whose
    statements and proofs hold unchanged over C3's judgments; after Huber, Canonicity for Cubical Type Theory,
    arXiv 1607.04156v2, §3, Case Si-C (p. 7) and Case Pa-C (p. 8).
    The proofs are LibCubical.OpenIntro's, taken at this row's
    syntax, judgments and computability.

    System: CartesianCircle. Layer: semantic metatheory.
    Dependencies: CartesianCircle.OpenInstances,
    CartesianCircle.OpenConversion, CartesianCircle.Injectivity,
    CartesianCircle.Functionality, CartesianCircle.Presupposition,
    LibCubical.OpenIntro, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export OpenInstances OpenConversion.
From Loquat.CartesianCircle Require Import Injectivity Functionality Presupposition.
From Loquat.LibCubical Require OpenIntro.
Import ListNotations.

(** The theorems below are proved by LibCubical.OpenIntro's, taken at
    C1a's and this row's syntax, judgments, computability, definitions
    and rules: [gen x] applies the library's [x] to them. *)

Local Notation gen x := (x dim cof dvar d0 d1 dscons dup cshift_ctx ty tm TSigma TPath pair
  fst snd plam papp ty_dsubst tm_dsubst ty_dsubst1 tm_dsubst1 ty_subst1 dshift_ctx wf_ctx
  wf_ty has_ty ty_eq tm_eq ocompty ocomp ocompfam
  (fun _ _ => eq_refl) (fun _ _ _ => eq_refl) (fun _ _ _ _ => eq_refl)
  (fun _ _ _ => eq_refl) (fun _ _ => eq_refl)
  dctx_id tm_dsubst_id ty_dsubst_subst1 ty_dsubst1_dup tm_dsubst1_dup
  T_pair E_sym E_fst_beta E_snd_beta E_path_beta E_papp0 E_papp1 wf_sigma_inv wf_path_inv
  has_ty_wf_ty tm_eq_has_ty wf_ctx_dsubst has_ty_dsubst ty_eq_subst1_arg
  ocompty_wf ocompty_sigma ocompty_path ocomp_sigma ocomp_path ocomp_typed ocompty_dsubst
  ocomp_dsubst ocompfam_here ocomp_conv ocomp_tm_eq).

(** * Pairs *)

Theorem ocomp_pair Delta A B u v :
  ocompty Delta (TSigma A B) -> ocomp Delta A u -> ocomp Delta (ty_subst1 u B) v ->
  ocomp Delta (TSigma A B) (pair u v).
Proof. apply (gen LibCubical.OpenIntro.ocomp_pair). Qed.

(** * Abstractions of a dimension *)

Theorem ocomp_plam Delta A a0 a1 t :
  wf_ctx [] Delta -> has_ty [] Delta (plam t) (TPath A a0 a1) ->
  (forall rho r,
     ocompty (dctx rho Delta) (ty_dsubst (dscons r rho) A) /\
     ocomp (dctx rho Delta) (ty_dsubst (dscons r rho) A) (tm_dsubst (dscons r rho) t)) ->
  ocompty Delta (TPath A a0 a1) /\ ocomp Delta (TPath A a0 a1) (plam t).
Proof. apply (gen LibCubical.OpenIntro.ocomp_plam). Qed.
