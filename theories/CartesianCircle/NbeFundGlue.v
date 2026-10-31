(** The cases of C3's fundamental lemma at the rules of Glue types: the
    motive of each rule's conclusion (NbeFundMotive.v) from the motives
    of its premises. The parts of a Glue type ([T] under its
    cofibration, [B], and [f] an equivalence at every substitution of
    dimensions) come from its motive by NbeValidDeep.v's inversion,
    which [ckv] alone does not give where the cofibration holds; the
    semantic rules are NbeSemGlue.v's, NbeSemUnglue.v's and
    NbeSemComGlue.v's.

    Source: Written here, following C1c's NbeFundamental.v
    (CartesianPiSigma), for the Glue types of Angiuli, Brunerie,
    Coquand, Harper, Hou (Favonia) and Licata, Syntax and models of
    Cartesian cubical type theory, Mathematical Structures in Computer
    Science 31, 2021, published version, §2.11 (p. 448), read in the
    completeness model (NbeSemJudg.v).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeFundMotive, CartesianCircle.NbeSemGlue,
    CartesianCircle.NbeSemUnglue, CartesianCircle.NbeSemComGlue,
    CartesianCircle.ContextLaws, CartesianCircle.DimStability,
    CartesianInterval.Entailment, CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Stability Entailment.
From Loquat.CartesianCircle Require Export NbeFundMotive.
From Loquat.CartesianCircle Require Import NbeSemGlue NbeSemUnglue NbeSemComGlue ContextLaws
  DimStability.
Import ListNotations.

(** The parts of a Glue type, semantically at every substitution. *)
Ltac cglue_parts K := let KT := fresh "KT" in let KB := fresh "KB" in let Hf := fresh "Hf" in
  destruct (cv_ty_glue_inv _ _ _ _ _ _ K) as (KT & KB & Hf).

(** * Formation and introduction *)

Lemma cfund_glue_ty phi Gamma a T f B : cv_ty phi Gamma B -> cv_ty (a :: phi) Gamma T ->
  cv_typing (a :: phi) Gamma f (equiv T B) -> cv_ty phi Gamma (TGlue a T f B).
Proof. intros HB HT Hf; exact (cv_ty_glue _ _ _ _ _ _ HT HB (proj1 Hf)). Qed.

Lemma cfund_glue phi Gamma a T f B t u : cv_ty phi Gamma (TGlue a T f B) ->
  cv_typing phi Gamma u B -> cv_typing (a :: phi) Gamma t T ->
  cv_tmeq (a :: phi) Gamma (app (equiv_fun f) t) u B ->
  cv_typing phi Gamma (glue a t u) (TGlue a T f B).
Proof.
  intros KG Hu Ht Htu; ctyping; [| exact KG].
  assert (Ha : entails (a :: phi) a) by (apply E_hyp; left; reflexivity).
  cglue_parts KG; csem csem_glue.
Qed.

Lemma cfund_unglue phi Gamma a T f B g : cv_typing (a :: phi) Gamma f (equiv T B) ->
  cv_typing phi Gamma g (TGlue a T f B) -> cv_typing phi Gamma (unglue a f g) B.
Proof.
  intros Hf' Hg; destruct (cv_ty_glue_inv _ _ _ _ _ _ (proj2 (proj2 (proj2 (proj2 Hg))))) as (KT & KB & Hf).
  ctyping; [| exact KB].
  assert (Ha : entails (a :: phi) a) by (apply E_hyp; left; reflexivity).
  clear Hf; csem csem_unglue.
Qed.

(** * Congruences *)

Lemma cfund_glue_cong phi Gamma a a' T f B t t' u u' : cv_ty phi Gamma (TGlue a T f B) ->
  entails (a :: phi) a' -> entails (a' :: phi) a ->
  cv_tmeq (a :: phi) Gamma t t' T -> cv_tmeq phi Gamma u u' B ->
  cv_tmeq (a :: phi) Gamma (app (equiv_fun f) t) u B ->
  cv_tmeq phi Gamma (glue a t u) (glue a' t' u') (TGlue a T f B).
Proof. intros KG E1 E2 Ht Hu Htu; split; [| exact KG]; cglue_parts KG; csem csem_glue. Qed.

Lemma cfund_unglue_cong phi Gamma a a' T f f' B g g' : cv_typing phi Gamma g (TGlue a T f B) ->
  entails (a :: phi) a' -> entails (a' :: phi) a ->
  cv_tmeq (a :: phi) Gamma f f' (equiv T B) -> cv_tmeq phi Gamma g g' (TGlue a T f B) ->
  cv_tmeq phi Gamma (unglue a f g) (unglue a' f' g') B.
Proof.
  intros Hg' E1 E2 Hf' Hg.
  destruct (cv_ty_glue_inv _ _ _ _ _ _ (proj2 (proj2 (proj2 (proj2 Hg'))))) as (KT & KB & Hf).
  split; [| exact KB]; clear Hg' Hf; csem csem_unglue.
Qed.

(** * Computation and η *)

Lemma cfund_glue_face phi Gamma a T f B t u : cv_typing phi Gamma (glue a t u) (TGlue a T f B) ->
  entails phi a -> cv_tmeq phi Gamma (glue a t u) t (TGlue a T f B).
Proof. intros H Ha; split; [csem csem_glue_face | exact (proj2 (proj2 (proj2 (proj2 H))))]. Qed.

Lemma cfund_unglue_face phi Gamma a T f B g : cv_typing phi Gamma g (TGlue a T f B) ->
  entails phi a -> cv_tmeq phi Gamma (unglue a f g) (app (equiv_fun f) g) B.
Proof.
  intros Hg Ha; destruct (cv_ty_glue_inv _ _ _ _ _ _ (proj2 (proj2 (proj2 (proj2 Hg))))) as (KT & KB & Hf).
  split; [| exact KB]; clear KT; csem csem_unglue_face.
Qed.

Lemma cfund_unglue_beta phi Gamma a T f B t u : cv_ty phi Gamma (TGlue a T f B) ->
  cv_typing phi Gamma u B -> cv_typing (a :: phi) Gamma t T ->
  cv_tmeq (a :: phi) Gamma (app (equiv_fun f) t) u B ->
  cv_tmeq phi Gamma (unglue a f (glue a t u)) u B.
Proof.
  intros KG Hu Ht Htu; split; [| exact (proj2 (proj2 (proj2 (proj2 Hu))))].
  cglue_parts KG; clear KT Hf Ht; csem csem_unglue_beta.
Qed.

Lemma cfund_glue_eta phi Gamma a T f B g : cv_typing phi Gamma g (TGlue a T f B) ->
  cv_tmeq phi Gamma g (glue a g (unglue a f g)) (TGlue a T f B).
Proof.
  intros Hg; split; [| exact (proj2 (proj2 (proj2 (proj2 Hg))))].
  destruct (cv_ty_glue_inv _ _ _ _ _ _ (proj2 (proj2 (proj2 (proj2 Hg))))) as (KT & KB & Hf).
  csem csem_glue_eta.
Qed.

(** * Composition at a Glue line *)

Lemma cfund_com_glue phi Gamma a T f B r r' c t b :
  cv_typing phi Gamma (com (TGlue a T f B) r r' c t b) (ty_dsubst1 r' (TGlue a T f B)) ->
  cv_tmeq phi Gamma (com (TGlue a T f B) r r' c t b) (com_glue a T f B r r' c t b)
    (ty_dsubst1 r' (TGlue a T f B)).
Proof.
  intros (_ & _ & Hcoh & _ & KA); split; [| exact KA]; clear KA.
  destruct (Hcoh _ _ _ _ _ _ eq_refl) as (KG & Ht & Hb & Htb); clear Hcoh.
  intros zeta; pose proof (cv_ty_dsubst (dup zeta) _ _ _ KG) as KG'.
  rewrite <- Stability.cshift_ctx_dsubst, <- dshift_ctx_dsubst in KG'; cbn [ty_dsubst] in KG'.
  destruct (cv_ty_glue_inv _ _ _ _ _ _ KG') as ((KT & _) & (KB & _) & Hf); clear KG.
  pose proof (ckv_csv _ _ _ _ (proj1 KG')) as HG; clear KG'.
  specialize (Ht (dup zeta)); specialize (Hb zeta); specialize (Htb zeta).
  dnorm; eapply csem_com_glue; dnorm; eauto.
Qed.
