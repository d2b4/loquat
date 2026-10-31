(** The cases of C3's fundamental lemma at the rules of the circle:
    the motive of each rule's conclusion (NbeFundMotive.v) from the
    motives of its premises. The typing of an [s1ind] keeps the
    premises of [T_s1ind] and those of its scrutinee's composition in
    its motive ([cs1ind_coh]), which the rules [E_s1ind_loop] and
    [E_s1ind_com] read, since they premise only that typing. The
    semantic rules are NbeSemS1.v's, NbeSemS1ind.v's,
    NbeSemS1indCong.v's and NbeSemS1indComRule.v's, and NbeSemS1indRhs.v's
    [cv_s1ind] types the [s1ind] at every substitution of dimensions.

    Source: Written here, after C2's NbeFundGlue.v (CartesianGlue),
    for the circle of Sterling and Angiuli, arXiv 2101.11479v2, Fig. 11,
    p. 21, as C3's Typing.v states its rules, read in the completeness
    model (NbeSemJudg.v).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeFundMotive, CartesianCircle.NbeSemS1indComRule,
    CartesianCircle.NbeSemS1, CartesianCircle.NbeSemS1ind,
    CartesianCircle.NbeKanLineCong, CartesianCircle.NbeKanValidDsubst,
    CartesianCircle.ContextLaws, CartesianCircle.DimStability,
    CartesianInterval.Stability, CartesianInterval.Entailment, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Stability Entailment.
From Loquat.CartesianCircle Require Export NbeFundMotive NbeSemS1indComRule.
From Loquat.CartesianCircle Require Import NbeSemS1 NbeSemS1ind NbeKanLineCong NbeKanValidDsubst ContextLaws
  DimStability.
Import ListNotations.

(** * Formation and introduction *)

Lemma cfund_s1 phi Gamma : cvctx phi Gamma -> cv_ty phi Gamma TS1.
Proof. intros HG; exact (cv_ty_s1 _ _ (cvctx_csem _ _ HG)). Qed.

Lemma cfund_base phi Gamma : cvctx phi Gamma -> cv_typing phi Gamma tbase TS1.
Proof.
  intros HG; ctyping; [intros zeta; exact (csem_base _ _ (cvctx_csem _ _ HG zeta)) | exact (cfund_s1 _ _ HG)].
Qed.

Lemma cfund_loop phi Gamma r : cvctx phi Gamma -> cv_typing phi Gamma (tloop r) TS1.
Proof.
  intros HG; ctyping; [intros zeta; exact (csem_loop_r _ _ _ (cvctx_csem _ _ HG zeta)) | exact (cfund_s1 _ _ HG)].
Qed.

(** * The eliminator *)

Lemma cfund_s1ind phi Gamma C b l x : cv_ty phi (TS1 :: Gamma) C ->
  cv_typing phi Gamma b (ty_subst1 tbase C) ->
  cv_typing (cshift_ctx phi) (dshift_ctx Gamma) l (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) ->
  cv_tmeq phi Gamma (tm_dsubst1 d0 l) b (ty_subst1 tbase C) ->
  cv_tmeq phi Gamma (tm_dsubst1 d1 l) b (ty_subst1 tbase C) ->
  cv_typing phi Gamma x TS1 -> cv_typing phi Gamma (s1ind C b l x) (ty_subst1 x C).
Proof.
  intros HC Hb Hl H0 H1 Hx.
  split; [exact (cv_s1ind _ _ _ _ _ _ _ HC (proj1 Hb) (proj1 Hl) (proj1 H0) (proj1 H1) (proj1 Hx)) |].
  split; [intros ? ? ? ? E; discriminate E |]; split; [intros ? ? ? ? ? ? E; discriminate E |]; split.
  - intros C1 b1 l1 x1 E; injection E as <- <- <- <-.
    exact (conj HC (conj (proj1 Hb) (conj (proj1 Hl) (conj (proj1 H0) (conj (proj1 H1)
      (conj (proj1 Hx) (proj1 (proj2 (proj2 Hx))))))))).
  - exact (cv_ty_subst1 _ _ _ _ _ (proj1 Hx) HC).
Qed.

(** * Equalities *)

Lemma cfund_loop_eq phi Gamma r r' : cvctx phi Gamma -> entails phi (ceq r r') ->
  cv_tmeq phi Gamma (tloop r) (tloop r') TS1.
Proof.
  intros HG Hr; split; [| exact (cfund_s1 _ _ HG)].
  intros zeta; exact (csem_loop _ _ _ _ (cvctx_csem _ _ HG zeta) (Stability.entails_subst _ _ Hr zeta)).
Qed.

Lemma cfund_loop_end phi Gamma r : cvctx phi Gamma -> entails phi (cor (ceq r d0) (ceq r d1)) ->
  cv_tmeq phi Gamma (tloop r) tbase TS1.
Proof.
  intros HG Hr; split; [| exact (cfund_s1 _ _ HG)].
  intros zeta; exact (csem_loop_end _ _ _ (cvctx_csem _ _ HG zeta) (Stability.entails_subst _ _ Hr zeta)).
Qed.

Lemma cfund_s1ind_cong phi Gamma C C' b b' l l' x x' :
  cv_typing phi Gamma (s1ind C b l x) (ty_subst1 x C) -> cv_tyeq phi (TS1 :: Gamma) C C' ->
  cv_tmeq phi Gamma b b' (ty_subst1 tbase C) ->
  cv_tmeq (cshift_ctx phi) (dshift_ctx Gamma) l l' (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) ->
  cv_tmeq phi Gamma x x' TS1 ->
  cv_tmeq phi Gamma (s1ind C b l x) (s1ind C' b' l' x') (ty_subst1 x C).
Proof.
  intros Hs (HS & KS & _) (Hb & _) (Hl & _) (Hx & _).
  destruct (proj1 (proj2 (proj2 (proj2 Hs))) _ _ _ _ eq_refl) as (_ & _ & _ & H0 & H1 & _).
  split; [| exact (proj2 (proj2 (proj2 (proj2 Hs))))].
  intros zeta; pose proof (csv_dsubst zeta _ _ _ _ HS) as HS'; pose proof (ckanv_dsubst zeta _ _ _ _ KS) as KS'.
  cbn [map] in HS', KS'; pose proof (Hl (dup zeta)) as L; specialize (Hb zeta); specialize (H0 zeta);
    specialize (H1 zeta); specialize (Hx zeta); dnorm.
  rewrite <- cshift_ctx_dsubst, <- dshift_ctx_dsubst in L.
  exact (csem_s1ind _ _ _ _ _ _ _ _ _ _ HS' KS' Hb L H0 H1 Hx).
Qed.

Lemma cfund_s1ind_base phi Gamma C b l :
  cv_typing phi Gamma (s1ind C b l tbase) (ty_subst1 tbase C) ->
  cv_tmeq phi Gamma (s1ind C b l tbase) b (ty_subst1 tbase C).
Proof.
  intros Hs; split; [| exact (proj2 (proj2 (proj2 (proj2 Hs))))].
  intros zeta; pose proof (proj1 Hs zeta) as H; dnorm; exact (csem_s1ind_base _ _ _ _ _ H).
Qed.

Lemma cfund_s1ind_loop phi Gamma C b l r :
  cv_typing phi Gamma (s1ind C b l (tloop r)) (ty_subst1 (tloop r) C) ->
  cv_tmeq phi Gamma (s1ind C b l (tloop r)) (tm_dsubst1 r l) (ty_subst1 (tloop r) C).
Proof.
  intros Hs; destruct (proj1 (proj2 (proj2 (proj2 Hs))) _ _ _ _ eq_refl) as (HC & Hb & Hl & H0 & H1 & _).
  split; [| exact (proj2 (proj2 (proj2 (proj2 Hs))))].
  pose proof (cv_ty_dsubst dshift _ _ _ HC) as HCs; cbn [map] in HCs.
  intros zeta; pose proof (csv_id _ _ _ _ (ckv_csv _ _ _ _ (proj1 (cv_ty_dsubst zeta _ _ _ HC)))) as W.
  pose proof (csv_id _ _ _ _ (ckv_csv _ _ _ _ (proj1 (cv_ty_dsubst (dup zeta) _ _ _ HCs)))) as Ws.
  pose proof (Hl (dup zeta)) as L; specialize (Hb zeta); specialize (H0 zeta); specialize (H1 zeta); dnorm.
  change (map (csubst dshift) phi) with (cshift_ctx phi) in Ws; change (dctx dshift Gamma) with (dshift_ctx Gamma) in Ws.
  rewrite <- cshift_ctx_dsubst, <- dshift_ctx_dsubst in Ws, L.
  exact (csem_s1ind_loop _ _ _ _ _ _ W Ws Hb L H0 H1).
Qed.

Lemma cfund_s1ind_com phi Gamma C b l r r' a t u :
  cv_typing phi Gamma (s1ind C b l (com TS1 r r' a t u)) (ty_subst1 (com TS1 r r' a t u) C) ->
  cv_tmeq phi Gamma (s1ind C b l (com TS1 r r' a t u)) (s1ind_com C b l r r' a t u)
    (ty_subst1 (com TS1 r r' a t u) C).
Proof.
  intros Hs; destruct (proj1 (proj2 (proj2 (proj2 Hs))) _ _ _ _ eq_refl) as (HC & Hb & Hl & H0 & H1 & _ & Hc).
  destruct (Hc _ _ _ _ _ _ eq_refl) as (KS & Ht & Hu & Htu); split.
  - exact (cv_s1ind_com_rule _ _ _ _ _ _ _ _ _ _ HC Hb Hl H0 H1 KS Ht Hu Htu).
  - exact (proj2 (proj2 (proj2 (proj2 Hs)))).
Qed.
