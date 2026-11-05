(** The cases of C4's fundamental lemma at the equations of the lift of
    a code (C4's Norm, part (n3d8h7), docs/plans/c4-norm.md): the motive
    of each rule's conclusion (NbeFundMotive.v) from the motives of its
    premises. The rules are NbeSemLiftCon.v's, NbeSemLiftCodes.v's and
    NbeSemCodesGlue.v's, and their Kan clauses NbeKanCon.v's,
    NbeKanCodePi.v's, NbeKanCodePath.v's, NbeKanCodeGlue.v's and
    NbeKanCodeLift.v's.

    Source: Written here, for the universes of C4; C3 (CartesianCircle)
    has none. The rules are those of Typing.v, read in the completeness
    model (NbeSemJudg.v).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeFundCodes, CartesianUniverses.NbeKanCon,
    CartesianUniverses.NbeKanCodePi, CartesianUniverses.NbeKanCodePath,
    CartesianUniverses.NbeKanCodeGlue, CartesianUniverses.NbeKanCodeLift,
    CartesianUniverses.NbeSemCodesGlue, CartesianUniverses.NbeSemLiftCon,
    CartesianUniverses.NbeSemLiftCodes, CartesianUniverses.DimStability,
    CartesianUniverses.SyntaxLaws, CartesianUniverses.ContextLaws,
    CartesianInterval.Entailment, CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Stability Entailment.
From Loquat.CartesianUniverses Require Export NbeFundCodes.
From Loquat.CartesianUniverses Require Import NbeKanCon NbeKanCodePi NbeKanCodePath NbeKanCodeGlue
  NbeKanCodeLift NbeSemCodesGlue NbeSemLiftCon NbeSemLiftCodes DimStability SyntaxLaws ContextLaws.
Import ListNotations.

(** * The lift of a code *)

Lemma cv_tmeq_lift_U phi Gamma l j : cvctx phi Gamma -> j < l ->
  cv_tmeq phi Gamma (clift (cU l j)) (cU (S l) j) (TU (S l)).
Proof.
  intros HG Hj; split; [| exact (cv_ty_univ_of _ _ _ HG)].
  intros zeta; exact (csem_lift_U _ _ _ _ (cvctx_csem _ _ HG zeta) Hj (csem_kan_cU _ _ _ _)).
Qed.

Lemma cv_tmeq_lift_bool phi Gamma l : cvctx phi Gamma ->
  cv_tmeq phi Gamma (clift (cbool l)) (cbool (S l)) (TU (S l)).
Proof.
  intros HG; split; [| exact (cv_ty_univ_of _ _ _ HG)].
  intros zeta; exact (csem_lift_bool _ _ _ (cvctx_csem _ _ HG zeta) (csem_kan_cbool _ _ _)).
Qed.

Lemma cv_tmeq_lift_s1 phi Gamma l : cvctx phi Gamma ->
  cv_tmeq phi Gamma (clift (cs1 l)) (cs1 (S l)) (TU (S l)).
Proof.
  intros HG; split; [| exact (cv_ty_univ_of _ _ _ HG)].
  intros zeta; exact (csem_lift_s1 _ _ _ (cvctx_csem _ _ HG zeta) (csem_kan_cs1 _ _ _)).
Qed.

Lemma cv_tmeq_lift_pi phi Gamma l a b : cv_typing phi Gamma a (TU l) -> cv_typing phi (TEl a :: Gamma) b (TU l) ->
  cv_tmeq phi Gamma (clift (cpi a b)) (cpi (clift a) (clift b)) (TU (S l)).
Proof.
  intros (Ha & _) (Hb & _); split; [| apply cv_ty_univ; intros zeta; exact (proj1 (proj1 (Ha zeta)))].
  intros zeta; apply csem_lift_pi; [exact (Ha zeta) | exact (Hb zeta) |
    exact (csem_kan_cpi _ _ _ _ _ (Ha zeta) (Hb zeta)) |].
  exact (csem_kan_clift _ _ _ _ (cv_eq_cpi _ _ _ _ _ _ _ Ha Hb zeta)).
Qed.

Lemma cv_tmeq_lift_sigma phi Gamma l a b : cv_typing phi Gamma a (TU l) -> cv_typing phi (TEl a :: Gamma) b (TU l) ->
  cv_tmeq phi Gamma (clift (csigma a b)) (csigma (clift a) (clift b)) (TU (S l)).
Proof.
  intros (Ha & _) (Hb & _); split; [| apply cv_ty_univ; intros zeta; exact (proj1 (proj1 (Ha zeta)))].
  intros zeta; apply csem_lift_sigma; [exact (Ha zeta) | exact (Hb zeta) |
    exact (csem_kan_csigma _ _ _ _ _ (Ha zeta) (Hb zeta)) |].
  exact (csem_kan_clift _ _ _ _ (cv_eq_csigma _ _ _ _ _ _ _ Ha Hb zeta)).
Qed.

Lemma cv_tmeq_lift_path phi Gamma l a a0 a1 : cv_typing (cshift_ctx phi) (dshift_ctx Gamma) a (TU l) ->
  cv_typing phi Gamma a0 (TEl (tm_dsubst1 d0 a)) -> cv_typing phi Gamma a1 (TEl (tm_dsubst1 d1 a)) ->
  cv_tmeq phi Gamma (clift (cpath a a0 a1)) (cpath (clift a) a0 a1) (TU (S l)).
Proof.
  intros (Ha & _) (H0 & _) (H1 & _); split; [| apply cv_ty_univ; intros zeta; exact (proj1 (proj1 (H0 zeta)))].
  intros zeta; pose proof (Ha (dup zeta)) as Hz; pose proof (H0 zeta) as H0z; pose proof (H1 zeta) as H1z.
  rewrite <- Stability.cshift_ctx_dsubst, <- dshift_ctx_dsubst in Hz; cbn [ty_dsubst] in H0z, H1z.
  rewrite tm_dsubst_dsubst1 in H0z, H1z.
  apply csem_lift_path; [exact Hz | exact H0z | exact H1z |
    exact (csem_kan_cpath _ _ _ _ _ _ (proj1 (proj1 H0z)) Hz) |].
  exact (csem_kan_clift _ _ _ _ (cv_eq_cpath _ _ _ _ _ _ _ _ _ Ha H0 H1 zeta)).
Qed.

Lemma cv_tmeq_lift_glue phi Gamma l c t f b : cv_typing phi Gamma b (TU l) -> cv_typing (c :: phi) Gamma t (TU l) ->
  cv_typing (c :: phi) Gamma f (equiv (TEl t) (TEl b)) ->
  cv_tmeq phi Gamma (clift (cglue c t f b)) (cglue c (clift t) f (clift b)) (TU (S l)).
Proof.
  intros (Hb & _) (Ht & _) (Hf & _); split; [| apply cv_ty_univ; intros zeta; exact (proj1 (proj1 (Hb zeta)))].
  intros zeta; pose proof (Hf zeta) as Hz; rewrite ty_dsubst_equiv in Hz; cbn [ty_dsubst] in Hz.
  apply csem_lift_glue; [exact (Hb zeta) | exact (Ht zeta) | exact Hz |
    exact (csem_kan_cglue _ _ _ _ _ _ _ (Hb zeta) (Ht zeta)) |].
  exact (csem_kan_clift _ _ _ _ (cv_eq_cglue _ _ _ _ _ _ _ _ _ _ _ (Entailment.entails_head _ _)
    (Entailment.entails_head _ _) Ht Hf Hb zeta)).
Qed.
