(** Computability of C3's Kan operation at Σ types, for open terms,
    given it at smaller types, or at the types no larger than either
    component: [com] is [com_sigma], a pair whose first
    component is a [com] in the line of the first components and whose
    second is a [com] in the line of the second, over the filling of the
    first; filling is computable when [com] is at the weakened line.

    Source: Written here, following C2's OpenKanSigma.v (CartesianGlue),
    whose statements and proofs hold unchanged over C3's judgments, and
    through it C1c's OpenKanSigma.v (CartesianPiSigma), with [com] asked
    at the types no larger than either component
    ([kan_comp_sigma_parts]), for the equation of [com] in Σ types of
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax
    and models of Cartesian cubical type theory, Mathematical Structures
    in Computer Science 31, 2021, published version, §2.8 (p. 445),
    after Huber, Canonicity for Cubical Type Theory, arXiv 1607.04156v2,
    Theorem 4.19 (1), filling, (14) (pp. 23–24), and case Si-C
    (pp. 25–26). The proofs are LibCubical.OpenKanSigma's, taken at
    C1a's and this row's syntax, judgments and computability. Its
    [kan_comp_sigma] states the first conclusion of Theorem 4.19 (1),
    the composition computable, from any [r] to any [r'] where the
    theorem's goes from [i0] to [i1]; the second, the composition forced
    equal to its reduct, is not stated. Filling is here a composition
    from [r] to a fresh dimension, computable when [com] is at the
    weakened line ([ocomp_fill]), where the paper's is a composition
    along the connection [i ∧ j] (p. 24).

    System: CartesianCircle. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export OpenKan ComPiSigmaSteps.
From Loquat.LibCubical Require OpenKanSigma.
Import ListNotations.

(** The theorems below are proved by LibCubical.OpenKanSigma's, taken at
    C1a's and this row's syntax, judgments, computability, definitions
    and rules: [gen x] applies the library's [x] to them. *)

Local Notation gen x := (x dim cof dvar dsubst dscons dshift dup dshift_dim csubst cshift
  cshift_ctx ceq entails cof_le
  ty tm TSigma fst snd com com_sigma fill ty_dsubst tm_dsubst tm_dshift ty_dsubst1
  tm_dsubst1 ty_subst1 dshift_ctx ty_size wf_ctx wf_ty has_ty ty_eq tm_eq kan_ok ocompty
  ocomp ocompfam ocomp_on kan_comp
  (fun _ _ => eq_refl) (fun _ _ => eq_refl) (fun _ _ _ => eq_refl) (fun _ => eq_refl)
  (fun _ => eq_refl) (fun _ => eq_refl) (fun _ _ _ _ _ => eq_refl) (fun _ _ => eq_refl)
  (fun _ _ => eq_refl) (fun _ _ _ => eq_refl) (fun _ _ => eq_refl) (fun _ _ => eq_refl)
  (fun _ _ _ _ _ _ _ _ => eq_refl) (fun _ _ _ _ => eq_refl) (fun _ => eq_refl)
  csubst_up_shift (dscons_comp dshift) Entailment.E_refl (fun _ _ H => H)
  ty_dsubst_ext ty_dsubst_comp ty_dsubst_id dctx_id dctx_dscons_dshift dshift_ctx_dsubst
  ty_dsubst1_dup ty_dsubst_subst1 ty_dsubst1_subst1 ty_size_dsubst ty_size_subst1
  ty_dsubst1_fill fill_dsubst1 tm_dsubst_com_sigma
  T_fst T_snd TE_sym E_sym E_conv E_com_refl E_com_sigma has_ty_kan has_ty_com_sigma
  com_sigma_fst com_sigma_snd (kan_ok_fill []) kan_ok_sigma_fst kan_ok_sigma_snd
  kan_ok_dsubst (fill_tube []) (proj2 (proj2 (proj2 (proj2 judg_dsubst)))) tm_eq_cof_le
  (wf_ctx_dshift []) wf_ctx_dsubst
  ocompty_sigma ocomp_sigma ocomp_proj ocompfam_stage ocompty_dsubst ocomp_dsubst
  ocomp_on_dsubst ocomp_conv ocomp_tm_eq).

(** * Filling *)

(** Filling is the [com] to a fresh dimension in the weakened line, so
    it is computable when [com] is there. *)
Lemma ocomp_fill Gamma A r r' a t b :
  kan_comp (ty_dsubst (dup dshift) A) ->
  wf_ctx [] Gamma -> kan_ok [] Gamma A r r' a t b -> ocompty (dshift_ctx Gamma) A ->
  ocomp_on (cshift a) (dshift_ctx Gamma) A t -> ocomp Gamma (ty_dsubst1 r A) b ->
  ocomp (dshift_ctx Gamma) A (fill A r a t b).
Proof. apply (gen LibCubical.OpenKanSigma.ocomp_fill). Qed.

(** * The components of [com_sigma], at one stage *)

Lemma com_sigma_ocomp Gamma A B r r' a t b :
  (forall C, ty_size C <= ty_size A -> kan_comp C) ->
  (forall C, ty_size C <= ty_size B -> kan_comp C) ->
  wf_ctx [] Gamma -> kan_ok [] Gamma (TSigma A B) r r' a t b ->
  ocompty (dshift_ctx Gamma) (TSigma A B) ->
  ocomp_on (cshift a) (dshift_ctx Gamma) (TSigma A B) t ->
  ocomp Gamma (ty_dsubst1 r (TSigma A B)) b ->
  ocomp Gamma (ty_dsubst1 r' A) (fst (com_sigma A B r r' a t b)) /\
  ocomp Gamma (ty_subst1 (fst (com_sigma A B r r' a t b)) (ty_dsubst1 r' B))
    (snd (com_sigma A B r r' a t b)).
Proof. apply (gen LibCubical.OpenKanSigma.com_sigma_ocomp). Qed.

(** * [com] at a Σ type *)

(** From [com] at the types no larger than either component, as the
    fiber of an equivalence needs (OpenFiber.v), whose path component
    is no smaller than the Glue type that composes in it. *)
Theorem kan_comp_sigma_parts A B :
  (forall C, ty_size C <= ty_size A -> kan_comp C) ->
  (forall C, ty_size C <= ty_size B -> kan_comp C) -> kan_comp (TSigma A B).
Proof. apply (gen LibCubical.OpenKanSigma.kan_comp_sigma_parts). Qed.

Corollary kan_comp_sigma A B :
  (forall C, ty_size C < ty_size (TSigma A B) -> kan_comp C) -> kan_comp (TSigma A B).
Proof. apply (gen LibCubical.OpenKanSigma.kan_comp_sigma). Qed.
