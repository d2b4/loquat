(** The cases of C5's fundamental lemma at the terms of sums: the
    motive (NbeFundMotive.v) of the typings of the injections and of
    [sumrec], of their congruences, of [sumrec]'s computation rules
    ([E_sumrec_inl], [E_sumrec_inr]) and of composition at a sum
    ([E_com_inl], [E_com_inr]), from the motives of the premises. The
    semantic rules are NbeSemSum.v's, NbeSemSumrec.v's,
    NbeSemSumrecInj.v's and NbeSemComSum.v's, and the Kan clauses of
    [com_u]'s codes that composition asks hold by NbeKanUGlueOff.v's
    [cuhyps_kan_all]. A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbeFundamental.v
    (CartesianUniverses) at its cases for Σ types and for composition
    at a Π type. The rules are those of Typing.v, read in the
    completeness model (NbeSemJudg.v).

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export NbeFundSumId.
From Loquat.CartesianTarget Require Import NbeSemSum NbeSemSumrec NbeSemSumrecInj NbeSemComSum
  NbeKanUGlueOff DimStability.
Import ListNotations.

#[local] Hint Resolve cuhyps_kan_all : core.

(** * Typings *)

Lemma cfund_inl phi Gamma A B t : cv_ty phi Gamma A -> cv_ty phi Gamma B -> cv_typing phi Gamma t A ->
  cv_typing phi Gamma (tinl t) (TSum A B).
Proof.
  intros KA KB Ht; pose proof (cv_ty_sum _ _ _ _ KA KB) as K; ctyping; [| exact K].
  clear K KA; csem csem_inl.
Qed.

Lemma cfund_inr phi Gamma A B t : cv_ty phi Gamma A -> cv_ty phi Gamma B -> cv_typing phi Gamma t B ->
  cv_typing phi Gamma (tinr t) (TSum A B).
Proof.
  intros KA KB Ht; pose proof (cv_ty_sum _ _ _ _ KA KB) as K; ctyping; [| exact K].
  clear K KB; csem csem_inr.
Qed.

Lemma cfund_sumrec phi Gamma A B C l r s : cv_ty phi (TSum A B :: Gamma) C ->
  cv_typing phi (A :: Gamma) l (sumrec_inl_ty C) -> cv_typing phi (B :: Gamma) r (sumrec_inr_ty C) ->
  cv_typing phi Gamma s (TSum A B) -> cv_typing phi Gamma (sumrec C l r s) (ty_subst1 s C).
Proof.
  intros KC Hl Hr Hs; pose proof (cv_ty_subst1 _ _ _ _ _ (proj1 Hs) KC) as K; ctyping; [| exact K].
  clear K; pose proof (cv_tyeq_refl _ _ _ KC) as HC; clear KC; csem csem_sumrec.
Qed.

(** * Congruences *)

Lemma cfund_inl_cong phi Gamma A B t t' : cv_ty phi Gamma A -> cv_ty phi Gamma B ->
  cv_tmeq phi Gamma t t' A -> cv_tmeq phi Gamma (tinl t) (tinl t') (TSum A B).
Proof.
  intros KA KB Ht; pose proof (cv_ty_sum _ _ _ _ KA KB) as K; split; [| exact K].
  clear K KA; csem csem_inl.
Qed.

Lemma cfund_inr_cong phi Gamma A B t t' : cv_ty phi Gamma A -> cv_ty phi Gamma B ->
  cv_tmeq phi Gamma t t' B -> cv_tmeq phi Gamma (tinr t) (tinr t') (TSum A B).
Proof.
  intros KA KB Ht; pose proof (cv_ty_sum _ _ _ _ KA KB) as K; split; [| exact K].
  clear K KB; csem csem_inr.
Qed.

Lemma cfund_sumrec_cong phi Gamma A B C C' l l' r r' s s' : cv_tyeq phi (TSum A B :: Gamma) C C' ->
  cv_tmeq phi (A :: Gamma) l l' (sumrec_inl_ty C) -> cv_tmeq phi (B :: Gamma) r r' (sumrec_inr_ty C) ->
  cv_tmeq phi Gamma s s' (TSum A B) ->
  cv_tmeq phi Gamma (sumrec C l r s) (sumrec C' l' r' s') (ty_subst1 s C).
Proof.
  intros HC Hl Hr Hs; split; [| exact (cv_ty_subst1 _ _ _ _ _ (cv_eq_l _ _ _ _ _ (proj1 Hs)) (proj1 (proj2 (proj2 HC))))].
  csem csem_sumrec.
Qed.

(** * Computation rules *)

Lemma cfund_sumrec_inl phi Gamma A B C l r t : cv_ty phi (TSum A B :: Gamma) C -> cv_ty phi Gamma B ->
  cv_typing phi (A :: Gamma) l (sumrec_inl_ty C) -> cv_typing phi Gamma t A ->
  cv_tmeq phi Gamma (sumrec C l r (tinl t)) (tm_subst1 t l) (ty_subst1 (tinl t) C).
Proof.
  intros KC KB Hl Ht; split.
  - clear KC KB; csem csem_sumrec_inl.
  - refine (cv_ty_subst1 _ _ (TSum A B) _ _ _ KC); clear KC Hl; csem csem_inl.
Qed.

Lemma cfund_sumrec_inr phi Gamma A B C l r t : cv_ty phi (TSum A B :: Gamma) C -> cv_ty phi Gamma A ->
  cv_typing phi (B :: Gamma) r (sumrec_inr_ty C) -> cv_typing phi Gamma t B ->
  cv_tmeq phi Gamma (sumrec C l r (tinr t)) (tm_subst1 t r) (ty_subst1 (tinr t) C).
Proof.
  intros KC KA Hr Ht; split.
  - clear KC KA; csem csem_sumrec_inr.
  - refine (cv_ty_subst1 _ _ (TSum A B) _ _ _ KC); clear KC Hr; csem csem_inr.
Qed.

(** * Composition at a sum *)

Lemma cfund_com_inl phi Gamma A B r r' a t b t' b' :
  cv_typing phi Gamma (com (TSum A B) r r' a t b) (ty_dsubst1 r' (TSum A B)) ->
  cv_tmeq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t (tinl t') (TSum A B) ->
  cv_tmeq phi Gamma b (tinl b') (ty_dsubst1 r (TSum A B)) ->
  cv_tmeq phi Gamma (com (TSum A B) r r' a t b) (tinl (com A r r' a t' b')) (ty_dsubst1 r' (TSum A B)).
Proof.
  intros (_ & _ & Hcoh & _ & _ & _ & KC) Hti Hbi.
  destruct (Hcoh _ _ _ _ _ _ eq_refl) as (KA & _ & _ & Htb); split; [| exact KC].
  pose proof (ckv_dc_line _ _ _ _ (proj1 KA)) as KA'; clear Hcoh KA KC; csem csem_com_inl.
Qed.

Lemma cfund_com_inr phi Gamma A B r r' a t b t' b' :
  cv_typing phi Gamma (com (TSum A B) r r' a t b) (ty_dsubst1 r' (TSum A B)) ->
  cv_tmeq (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t (tinr t') (TSum A B) ->
  cv_tmeq phi Gamma b (tinr b') (ty_dsubst1 r (TSum A B)) ->
  cv_tmeq phi Gamma (com (TSum A B) r r' a t b) (tinr (com B r r' a t' b')) (ty_dsubst1 r' (TSum A B)).
Proof.
  intros (_ & _ & Hcoh & _ & _ & _ & KC) Hti Hbi.
  destruct (Hcoh _ _ _ _ _ _ eq_refl) as (KA & _ & _ & Htb); split; [| exact KC].
  pose proof (ckv_dc_line _ _ _ _ (proj1 KA)) as KA'; clear Hcoh KA KC; csem csem_com_inr.
Qed.

(** * Examples *)

(** At the empty context, [sumrec] at a left injection equals its left
    branch at the injected term, in the model at every substitution of
    dimensions. *)
Example cfund_sumrec_inl_closed A B C l r t :
  cv_ty [] [TSum A B] C -> cv_ty [] [] B -> cv_typing [] [A] l (sumrec_inl_ty C) -> cv_typing [] [] t A ->
  cv_eq [] [] (sumrec C l r (tinl t)) (tm_subst1 t l) (ty_subst1 (tinl t) C).
Proof. intros KC KB Hl Ht; exact (proj1 (cfund_sumrec_inl _ _ _ _ _ _ _ _ KC KB Hl Ht)). Qed.
