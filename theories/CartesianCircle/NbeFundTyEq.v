(** The cases of C3's fundamental lemma at the congruences of the type
    formers and at a Glue type on its cofibration: the motive of an
    equality of types ([cv_tyeq], NbeFundMotive.v) from the motives of
    the rule's premises. Each side is valid by the formation laws of
    NbeValidDeep.v, the right one after its context, cofibration or
    types are converted along the equalities of its parts; the pair is
    semantically equal by the formation rules of the completeness
    model, and Kan against each other by NbeKanLineCong.v.

    Source: Written here, following C1c's NbeFundamental.v
    (CartesianPiSigma), its cases [TE_pi], [TE_sigma] and [TE_path],
    for the Glue types of Angiuli, Brunerie, Coquand, Harper, Hou
    (Favonia) and Licata, Syntax and models of Cartesian cubical type
    theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.11 (p. 448), read in the completeness model
    (NbeSemJudg.v).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeFundMotive, CartesianCircle.NbeKanLineCong,
    CartesianCircle.NbeKanValidDsubst, CartesianCircle.NbeSemGlueTy,
    CartesianCircle.NbeSemPath, CartesianCircle.ContextLaws,
    CartesianCircle.ComGlueLaws, CartesianCircle.SyntaxLaws,
    CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Stability.
From Loquat.CartesianCircle Require Export NbeFundMotive.
From Loquat.CartesianCircle Require Import NbeKanLineCong NbeKanValidDsubst NbeSemGlueTy
  NbeSemPath ContextLaws ComGlueLaws SyntaxLaws.
Import ListNotations.

(** * Semantic equality of two types at every substitution *)

Lemma csv_sigma phi Gamma A A' B B' : csv phi Gamma A A' -> csv phi (A :: Gamma) B B' ->
  csv phi Gamma (TSigma A B) (TSigma A' B').
Proof. intros HA HB zeta; exact (csem_ty_sigma _ _ _ _ _ _ (HA zeta) (HB zeta)). Qed.

Lemma csv_path phi Gamma A A' a0 a0' a1 a1' : csv (cshift_ctx phi) (dshift_ctx Gamma) A A' ->
  cv_eq phi Gamma a0 a0' (ty_dsubst1 d0 A) -> cv_eq phi Gamma a1 a1' (ty_dsubst1 d1 A) ->
  csv phi Gamma (TPath A a0 a1) (TPath A' a0' a1').
Proof.
  intros HA H0 H1 zeta; specialize (H0 zeta); specialize (H1 zeta).
  rewrite ty_dsubst_dsubst1 in H0, H1.
  pose proof (HA (dup zeta)) as H.
  rewrite <- Stability.cshift_ctx_dsubst, <- dshift_ctx_dsubst in H.
  exact (csem_ty_path _ _ _ _ _ _ _ _ H H0 H1).
Qed.

(** The instances of a line at a direction. *)
Lemma csv_dsubst1 phi Gamma A A' r : csv (cshift_ctx phi) (dshift_ctx Gamma) A A' ->
  csv phi Gamma (ty_dsubst1 r A) (ty_dsubst1 r A').
Proof.
  intros K; pose proof (csv_dsubst (dscons r dvar) _ _ _ _ K) as H.
  rewrite Stability.cshift_ctx_dsubst1, dshift_ctx_dsubst1 in H; exact H.
Qed.

(** * The congruences *)

Lemma cv_tyeq_pi phi Gamma A A' B B' : cv_tyeq phi Gamma A A' -> cv_tyeq phi (A :: Gamma) B B' ->
  cv_tyeq phi Gamma (TPi A B) (TPi A' B').
Proof.
  intros (HA & KA & LA & RA) (HB & KB & LB & RB).
  pose proof (cv_ty_ctx_conv _ _ _ _ _ HA RB) as RB'.
  split; [exact (csv_pi _ _ _ _ _ _ HA HB) |].
  split; [exact (ckanv_pi _ _ _ _ _ _ KA KB (ckv_csv _ _ _ _ (proj1 LB)) (ckv_csv _ _ _ _ (proj1 RB'))) |].
  exact (conj (cv_ty_pi _ _ _ _ LA LB) (cv_ty_pi _ _ _ _ RA RB')).
Qed.

Lemma cv_tyeq_sigma phi Gamma A A' B B' : cv_tyeq phi Gamma A A' -> cv_tyeq phi (A :: Gamma) B B' ->
  cv_tyeq phi Gamma (TSigma A B) (TSigma A' B').
Proof.
  intros (HA & KA & LA & RA) (HB & KB & LB & RB).
  pose proof (cv_ty_ctx_conv _ _ _ _ _ HA RB) as RB'.
  split; [exact (csv_sigma _ _ _ _ _ _ HA HB) |].
  split; [exact (ckanv_sigma _ _ _ _ _ _ KA KB (ckv_csv _ _ _ _ (proj1 LB)) (ckv_csv _ _ _ _ (proj1 RB'))) |].
  exact (conj (cv_ty_sigma _ _ _ _ LA LB) (cv_ty_sigma _ _ _ _ RA RB')).
Qed.

Lemma cv_tyeq_path phi Gamma A A' a0 a0' a1 a1' :
  cv_tyeq (cshift_ctx phi) (dshift_ctx Gamma) A A' ->
  cv_eq phi Gamma a0 a0' (ty_dsubst1 d0 A) -> cv_eq phi Gamma a1 a1' (ty_dsubst1 d1 A) ->
  cv_tyeq phi Gamma (TPath A a0 a1) (TPath A' a0' a1').
Proof.
  intros (HA & KA & LA & RA) H0 H1.
  split; [exact (csv_path _ _ _ _ _ _ _ _ HA H0 H1) |].
  split; [exact (ckanv_path _ _ _ _ _ _ _ _ KA) |].
  split; [exact (cv_ty_path _ _ _ _ _ LA (cv_eq_l _ _ _ _ _ H0) (cv_eq_l _ _ _ _ _ H1)) |].
  apply (cv_ty_path _ _ _ _ _ RA); intros zeta;
    [ refine (csem_tm_conv _ _ _ _ _ _ (cv_eq_l _ _ _ _ _ (cv_eq_sym _ _ _ _ _ H0) zeta) _);
      exact (csv_dsubst1 _ _ _ _ d0 HA zeta)
    | refine (csem_tm_conv _ _ _ _ _ _ (cv_eq_l _ _ _ _ _ (cv_eq_sym _ _ _ _ _ H1) zeta) _);
      exact (csv_dsubst1 _ _ _ _ d1 HA zeta) ].
Qed.

(** Two Glue types with equivalent cofibrations and equal parts, the
    left one well formed. *)
Lemma cv_tyeq_glue phi Gamma a a' T T' f f' B B' : cv_ty phi Gamma (TGlue a T f B) ->
  entails (a :: phi) a' -> entails (a' :: phi) a ->
  cv_tyeq (a :: phi) Gamma T T' -> cv_eq (a :: phi) Gamma f f' (equiv T B) ->
  cv_tyeq phi Gamma B B' -> cv_tyeq phi Gamma (TGlue a T f B) (TGlue a' T' f' B').
Proof.
  intros LG E1 E2 (HT & KT & _ & RT) Hf (HB & KB & _ & RB).
  pose proof (Stability.cof_le_swap _ _ _ E2) as Hsw.
  split; [| split; [exact (ckanv_glue _ _ _ _ _ _ _ _ _ _ E1 E2 HT HB Hf KT KB) | split; [exact LG |]]].
  - intros zeta; cbn [ty_dsubst].
    pose proof (Hf zeta) as Hz; rewrite ty_dsubst_equiv in Hz.
    pose proof (csv_equiv _ _ _ _ _ _ HT (csv_le _ _ _ _ _ (Stability.cof_le_tl _ _) HB) zeta) as HE.
    rewrite !ty_dsubst_equiv in HE.
    exact (csem_ty_glue _ _ _ _ _ _ _ _ _ _ (Stability.entails_subst _ _ E1 zeta)
      (Stability.entails_subst _ _ E2 zeta) (HT zeta) Hz (HB zeta) HE).
  - apply (cv_ty_glue _ _ _ _ _ _ (cv_ty_le _ _ _ _ Hsw RT) RB).
    intros zeta; apply (csem_tm_le _ _ _ _ _ _ (Stability.cof_le_csubst _ _ zeta Hsw)).
    exact (csem_equiv_conv _ _ _ _ _ _ _ _ HT (csv_le _ _ _ _ _ (Stability.cof_le_tl _ _) HB)
      (cv_eq_l _ _ _ _ _ (cv_eq_sym _ _ _ _ _ Hf)) zeta).
Qed.

(** * A Glue type on its cofibration *)

Lemma cv_tyeq_glue_face phi Gamma a T f B : cv_ty phi Gamma (TGlue a T f B) -> entails phi a ->
  cv_tyeq phi Gamma (TGlue a T f B) T.
Proof.
  intros LG Ha; destruct (cv_ty_glue_inv _ _ _ _ _ _ LG) as (CT & _ & _).
  pose proof (cv_ty_le _ _ _ _ (Stability.cof_le_cut _ _ Ha) CT) as KT.
  split; [exact (csv_glue_face _ _ _ _ _ _ (ckv_csv _ _ _ _ (proj1 LG)) Ha) |].
  exact (conj (ckanv_glue_face_l _ _ _ _ _ _ _ Ha (ckanv_ckv _ _ _ _ (proj1 KT))) (conj LG KT)).
Qed.
