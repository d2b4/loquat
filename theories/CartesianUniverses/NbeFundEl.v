(** The cases of C4's fundamental lemma at the decodings (C4's Norm,
    part (n3d8h7), docs/plans/c4-norm.md): a decoding is Kan against
    every right side (NbeKanLineEl.v's [ckan_line_el]), so an equality of
    types with a decoding on the left asks only that its sides are valid
    and semantically equal; the rules are NbeSemEl.v's, NbeSemCodes.v's,
    NbeSemElCodes.v's, NbeSemCodesGlue.v's and NbeSemElLift.v's. The right
    side's validity at the codes of Π, Σ, path and Glue types reads the
    code's parts, which its typing keeps in its motive ([ccode_coh]),
    since those equalities premise only that typing.

    Source: Written here, for the universes of C4; C3 (CartesianCircle)
    has none. The rules are those of Typing.v, read in the completeness
    model (NbeSemJudg.v).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeFundCodes,
    CartesianUniverses.NbeSemCodes, CartesianUniverses.NbeSemCodesGlue,
    CartesianUniverses.NbeSemElCodes, CartesianUniverses.NbeSemElLift, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export NbeFundCodes.
From Loquat.CartesianUniverses Require Import NbeSemCodes NbeSemCodesGlue NbeSemElCodes NbeSemElLift.
Import ListNotations.

(** * Equalities of a decoding of a code with its type *)

Lemma cv_tyeq_el_U phi Gamma l j : cvctx phi Gamma -> j < l -> cv_tyeq phi Gamma (TEl (cU l j)) (TU j).
Proof.
  intros HG Hj; apply (cv_tyeq_el_l _ _ _ l); [exact (proj1 (cfund_cU _ _ _ _ HG Hj)) | | exact (cv_ty_univ_of _ _ _ HG)].
  intros zeta; exact (csem_el_U _ _ _ _ (cvctx_csem _ _ HG zeta)).
Qed.

Lemma cv_tyeq_el_bool phi Gamma l : cvctx phi Gamma -> cv_tyeq phi Gamma (TEl (cbool l)) TBool.
Proof.
  intros HG; apply (cv_tyeq_el_l _ _ _ l); [exact (proj1 (cfund_cbool _ _ _ HG)) | |
    exact (cv_ty_bool _ _ (cvctx_csem _ _ HG))].
  intros zeta; exact (csem_el_bool _ _ _ (cvctx_csem _ _ HG zeta)).
Qed.

Lemma cv_tyeq_el_s1 phi Gamma l : cvctx phi Gamma -> cv_tyeq phi Gamma (TEl (cs1 l)) TS1.
Proof.
  intros HG; apply (cv_tyeq_el_l _ _ _ l); [exact (proj1 (cfund_cs1 _ _ _ HG)) | |
    exact (cv_ty_s1 _ _ (cvctx_csem _ _ HG))].
  intros zeta; exact (csem_el_s1 _ _ _ (cvctx_csem _ _ HG zeta)).
Qed.

Lemma cv_tyeq_el_pi phi Gamma l a b : cv_typing phi Gamma (cpi a b) (TU l) ->
  cv_tyeq phi Gamma (TEl (cpi a b)) (TPi (TEl a) (TEl b)).
Proof.
  intros H; destruct (proj1 (proj1 (proj2 (proj2 (proj2 (proj2 H))))) a b (or_introl eq_refl)) as (j & Ha & Hb).
  apply (cv_tyeq_el_l _ _ _ l); [exact (proj1 H) | |].
  - intros zeta; exact (csem_el_pi _ _ _ _ _ (proj1 H zeta)).
  - exact (cv_ty_pi _ _ _ _ (cv_ty_el_has _ _ _ _ Ha) (cv_ty_el_has _ _ _ _ Hb)).
Qed.

Lemma cv_tyeq_el_sigma phi Gamma l a b : cv_typing phi Gamma (csigma a b) (TU l) ->
  cv_tyeq phi Gamma (TEl (csigma a b)) (TSigma (TEl a) (TEl b)).
Proof.
  intros H; destruct (proj1 (proj1 (proj2 (proj2 (proj2 (proj2 H))))) a b (or_intror eq_refl)) as (j & Ha & Hb).
  apply (cv_tyeq_el_l _ _ _ l); [exact (proj1 H) | |].
  - intros zeta; exact (csem_el_sigma _ _ _ _ _ (proj1 H zeta)).
  - exact (cv_ty_sigma _ _ _ _ (cv_ty_el_has _ _ _ _ Ha) (cv_ty_el_has _ _ _ _ Hb)).
Qed.

Lemma cv_tyeq_el_path phi Gamma l a a0 a1 : cv_typing phi Gamma (cpath a a0 a1) (TU l) ->
  cv_tyeq phi Gamma (TEl (cpath a a0 a1)) (TPath (TEl a) a0 a1).
Proof.
  intros H; destruct (proj1 (proj2 (proj1 (proj2 (proj2 (proj2 (proj2 H)))))) a a0 a1 eq_refl) as (j & Ha & H0 & H1).
  apply (cv_tyeq_el_l _ _ _ l); [exact (proj1 H) | |].
  - intros zeta; exact (csem_el_path _ _ _ _ _ _ (proj1 H zeta)).
  - exact (cv_ty_path _ _ _ _ _ (cv_ty_el_has _ _ _ _ Ha) H0 H1).
Qed.

Lemma cv_tyeq_el_glue phi Gamma l c t f b : cv_typing phi Gamma (cglue c t f b) (TU l) ->
  cv_tyeq phi Gamma (TEl (cglue c t f b)) (TGlue c (TEl t) f (TEl b)).
Proof.
  intros H; destruct (proj2 (proj2 (proj1 (proj2 (proj2 (proj2 (proj2 H)))))) c t f b eq_refl) as (j & Hb & Ht & Hf).
  apply (cv_tyeq_el_l _ _ _ l); [exact (proj1 H) | |].
  - intros zeta; exact (csem_el_glue _ _ _ _ _ _ _ (proj1 H zeta)).
  - exact (cv_ty_glue _ _ _ _ _ _ (cv_ty_el_has _ _ _ _ Ht) (cv_ty_el_has _ _ _ _ Hb) Hf).
Qed.

Lemma cv_tyeq_el_lift phi Gamma l a : cv_typing phi Gamma a (TU l) ->
  cv_tyeq phi Gamma (TEl (clift a)) (TEl a).
Proof.
  intros H; apply (cv_tyeq_el_l _ _ _ (S l)); [exact (proj1 (cfund_clift _ _ _ _ H)) | |
    exact (cv_ty_el_has _ _ _ _ (proj1 H))].
  intros zeta; exact (csem_el_lift _ _ _ _ (proj1 H zeta)).
Qed.
