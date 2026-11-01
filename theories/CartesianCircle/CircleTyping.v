(** The typing of the circle's eliminator and of the right sides of its
    equations in C3: the inversion of [s1ind], its loop branch as a
    path, the right sides of Sterling and Angiuli's equations of
    [ind_S1] at [loop] and on a composition in [S1], and of the
    congruence of [ind_S1].

    Source: Written here, for the rules of the circle of Sterling and
    Angiuli, Normalization for Cubical Type Theory, LICS 2021, arXiv
    2101.11479v2, Fig. 2 (p. 4), and their equation of [ind_S1] on
    [hcom_S1] (Fig. 11, p. 21), whose right side Typing.v's
    [s1ind_com] states. That right side is typed as C2's right sides
    of [com] are (ComPiSigmaTyping.v, CartesianGlue): its line is the
    motive at the filling of the composition, which is the tube on
    [α] (FillTyping.v's [fill_tube]), the base at [r] ([fill_base])
    and the composition at [r'] ([Induction.v]'s [fill_dsubst1]).

    System: CartesianCircle. Layer: syntactic metatheory.
    Dependencies: CartesianCircle.FillTyping,
    CartesianCircle.TypingInversion, CartesianCircle.Functionality,
    CartesianCircle.Injectivity, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianCircle Require Export FillTyping TypingInversion.
From Loquat.CartesianCircle Require Import Functionality Injectivity.
Import ListNotations.

(** * Inversion *)

Lemma s1ind_inv phi Gamma C b l x X :
  has_ty phi Gamma (s1ind C b l x) X ->
  wf_ty phi (TS1 :: Gamma) C /\ has_ty phi Gamma b (ty_subst1 tbase C) /\
  has_ty (cshift_ctx phi) (dshift_ctx Gamma) l (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) /\
  tm_eq phi Gamma (tm_dsubst1 d0 l) b (ty_subst1 tbase C) /\
  tm_eq phi Gamma (tm_dsubst1 d1 l) b (ty_subst1 tbase C) /\
  has_ty phi Gamma x TS1.
Proof.
  intros H; remember (s1ind C b l x) as w eqn:E; induction H; inversion E; subst; auto.
  now repeat split.
Qed.

(** * Laws of the motive *)

(** The motive weakened past a dimension, at a term, then at a
    dimension. *)
Lemma ty_dsubst1_motive s u C :
  ty_dsubst1 s (ty_subst1 u (ty_dshift C)) = ty_subst1 (tm_dsubst1 s u) C.
Proof.
  unfold ty_dsubst1; rewrite ty_dsubst_subst1, ty_dsubst_dscons_dshift, ty_dsubst_id.
  reflexivity.
Qed.

(** The tube of [s1ind_com] at a dimension. *)
Lemma tm_dsubst1_s1ind_tube s C b l t :
  tm_dsubst1 s (s1ind (ty_dshift C) (tm_dshift b) (tm_dsubst (dup dshift) l) t)
  = s1ind C b l (tm_dsubst1 s t).
Proof.
  unfold tm_dsubst1, tm_dshift; cbn [tm_dsubst].
  rewrite ty_dsubst_dscons_dshift, ty_dsubst_id, !tm_dsubst_comp, tm_dsubst_id.
  f_equal; etransitivity; [| apply tm_dsubst_id]; apply tm_dsubst_ext; intros [|n]; reflexivity.
Qed.

(** * The right sides *)

(** [l] and an equal [l'] agree at an endpoint of the loop, at the
    motive at [base]. *)
Lemma tm_eq_loop_end phi Gamma C l l' e :
  wf_ctx phi Gamma -> wf_ty phi (TS1 :: Gamma) C ->
  entails phi (cor (ceq e d0) (ceq e d1)) ->
  tm_eq (cshift_ctx phi) (dshift_ctx Gamma) l l' (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) ->
  tm_eq phi Gamma (tm_dsubst1 e l) (tm_dsubst1 e l') (ty_subst1 tbase C).
Proof.
  intros HG HC He Hl; pose proof (tm_eq_dsubst1 _ _ _ _ _ e Hl) as H.
  rewrite ty_dsubst1_motive in H; change (tm_dsubst1 e (tloop (dvar 0))) with (tloop e) in H.
  apply E_conv with (ty_subst1 (tloop e) C); [exact H |].
  exact (ty_eq_subst1_arg _ _ _ _ _ _ HG HC (T_loop _ _ e HG) (E_loop_end _ _ _ HG He)).
Qed.

(** The loop branch of [s1ind], a path from the branch at [base] to
    itself along the motive at [loop]. *)
Lemma has_ty_loop_branch phi Gamma C b l :
  wf_ty phi (TS1 :: Gamma) C -> has_ty phi Gamma b (ty_subst1 tbase C) ->
  has_ty (cshift_ctx phi) (dshift_ctx Gamma) l (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) ->
  tm_eq phi Gamma (tm_dsubst1 d0 l) b (ty_subst1 tbase C) ->
  tm_eq phi Gamma (tm_dsubst1 d1 l) b (ty_subst1 tbase C) ->
  has_ty phi Gamma (plam l) (TPath (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) b b).
Proof.
  intros HC Hb Hl H0 H1; pose proof (proj1 (proj2 (proj2 judg_wf_ctx)) _ _ _ _ Hb) as HG.
  assert (He : forall e, entails phi (cor (ceq e d0) (ceq e d1)) ->
    ty_eq phi Gamma (ty_subst1 tbase C) (ty_dsubst1 e (ty_subst1 (tloop (dvar 0)) (ty_dshift C)))).
  { intros e He; rewrite ty_dsubst1_motive; change (tm_dsubst1 e (tloop (dvar 0))) with (tloop e).
    exact (ty_eq_subst1_arg _ _ _ _ _ _ HG HC (T_base _ _ HG) (E_sym _ _ _ _ _ (E_loop_end _ _ _ HG He))). }
  apply T_plam; [exact Hl | apply (E_conv _ _ _ _ _ _ H0) | apply (E_conv _ _ _ _ _ _ H1)];
    apply He; [apply Entailment.E_or_l | apply Entailment.E_or_r]; apply Entailment.E_refl.
Qed.

(** The right side of the congruence of [s1ind], given its parts
    typed. *)
Lemma has_ty_s1ind_eq phi Gamma C C' b b' l l' x x' X :
  has_ty phi Gamma (s1ind C b l x) X ->
  ty_eq phi (TS1 :: Gamma) C C' -> wf_ty phi (TS1 :: Gamma) C' ->
  tm_eq phi Gamma b b' (ty_subst1 tbase C) -> has_ty phi Gamma b' (ty_subst1 tbase C) ->
  tm_eq (cshift_ctx phi) (dshift_ctx Gamma) l l' (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) ->
  has_ty (cshift_ctx phi) (dshift_ctx Gamma) l' (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) ->
  tm_eq phi Gamma x x' TS1 -> has_ty phi Gamma x' TS1 ->
  has_ty phi Gamma (s1ind C' b' l' x') (ty_subst1 x C).
Proof.
  intros Hs HCC' HC' Hbb Hb2 Hll Hl2 Hxx Hx2.
  destruct (s1ind_inv _ _ _ _ _ _ _ Hs) as (HC & Hb & _ & H0 & H1 & Hx).
  pose proof (proj1 (proj2 (proj2 judg_wf_ctx)) _ _ _ _ Hb) as HG.
  pose proof (wf_ctx_dshift _ _ HG) as HGd.
  pose proof (ty_eq_subst1 _ _ _ _ _ _ HG HCC' (T_base _ _ HG)) as EB.
  assert (Hend : forall e, entails phi (cor (ceq e d0) (ceq e d1)) ->
    tm_eq phi Gamma (tm_dsubst1 e l) b (ty_subst1 tbase C) ->
    tm_eq phi Gamma (tm_dsubst1 e l') b' (ty_subst1 tbase C')).
  { intros e He Hlb; apply E_conv with (ty_subst1 tbase C); [| exact EB].
    exact (E_trans _ _ _ _ _ _ (E_sym _ _ _ _ _ (tm_eq_loop_end _ _ _ _ _ e HG HC He Hll))
      (E_trans _ _ _ _ _ _ Hlb Hbb)). }
  apply T_conv with (ty_subst1 x' C').
  - apply T_s1ind; [exact HC' | exact (T_conv _ _ _ _ _ Hb2 EB) | |
      exact (Hend d0 (Entailment.E_or_l _ _ _ (Entailment.E_refl _ _)) H0)
      | exact (Hend d1 (Entailment.E_or_r _ _ _ (Entailment.E_refl _ _)) H1) | exact Hx2].
    exact (T_conv _ _ _ _ _ Hl2 (ty_eq_subst1 _ _ _ _ _ _ HGd (ty_eq_dshift _ _ _ _ HCC')
      (T_loop _ _ (dvar 0) HGd))).
  - exact (TE_sym _ _ _ _ (TE_trans _ _ _ _ _ (ty_eq_subst1_arg _ _ _ _ _ _ HG HC Hx Hxx)
      (ty_eq_subst1 _ _ _ _ _ _ HG HCC' Hx2))).
Qed.

Lemma has_ty_s1ind_loop phi Gamma C b l r X :
  has_ty phi Gamma (s1ind C b l (tloop r)) X ->
  has_ty phi Gamma (tm_dsubst1 r l) (ty_subst1 (tloop r) C).
Proof.
  intros H; destruct (s1ind_inv _ _ _ _ _ _ _ H) as (_ & _ & Hl & _).
  pose proof (has_ty_dsubst1 _ _ _ _ r Hl) as Hr.
  now rewrite ty_dsubst1_motive in Hr.
Qed.

Lemma has_ty_s1ind_com phi Gamma C b l r r' a t u X :
  has_ty phi Gamma (s1ind C b l (com TS1 r r' a t u)) X ->
  has_ty phi Gamma (s1ind_com C b l r r' a t u) (ty_subst1 (com TS1 r r' a t u) C).
Proof.
  intros H; destruct (s1ind_inv _ _ _ _ _ _ _ H) as (HC & Hb & Hl & H0 & H1 & Hx).
  pose proof (com_inv _ _ _ _ _ _ _ _ _ Hx) as Hk; pose proof Hk as (_ & Ht & Hu & Htu).
  pose proof (proj1 (proj2 (proj2 judg_wf_ctx)) _ _ _ _ Hb) as HG.
  pose proof (proj1 (proj2 (proj2 judg_wf_ctx)) _ _ _ _ Ht) as HGs.
  pose proof (wf_ctx_dshift _ _ HG) as HGd; pose proof (wf_ctx_cof_weaken _ a _ HG) as HGa.
  pose proof (T_s1ind _ _ _ _ _ _ HC Hb Hl H0 H1 Hu) as Hsu.
  pose proof (has_ty_fill _ _ _ _ _ _ _ _ Hk) as HF.
  pose proof (fill_tube _ _ _ _ _ _ _ _ Hk) as HFt.
  pose proof (fill_base _ _ _ _ _ _ _ _ Hk) as HFb.
  pose proof (proj2 (proj2 (proj2 (proj2 judg_cof_le))) _ _ _ _ _ HFb (a :: phi)
    (cof_le_tl _ _)) as HFba.
  set (F := fill TS1 r a t u) in *; set (A := ty_subst1 F (ty_dshift C)).
  enough (Hc : has_ty phi Gamma (s1ind_com C b l r r' a t u) (ty_dsubst1 r' A))
    by (unfold A in Hc; rewrite ty_dsubst1_motive in Hc; unfold F in Hc;
        now rewrite fill_dsubst1 in Hc).
  (* The premises of [s1ind] weakened past [z], and under [α]. *)
  pose proof (has_ty_dshift _ _ _ _ Hsu) as Hsd; unfold tm_dshift in Hsd;
    cbn [tm_dsubst] in Hsd.
  destruct (s1ind_inv _ _ _ _ _ _ _ Hsd) as (HCd & _).
  destruct (s1ind_inv _ _ _ _ _ _ _ (has_ty_cof_weaken _ (cshift a) _ _ _ Hsd))
    as (HCs & Hbs & Hls & H0s & H1s & _).
  destruct (s1ind_inv _ _ _ _ _ _ _ (has_ty_cof_weaken _ a _ _ _ Hsu))
    as (HCa & Hba & Hla & H0a & H1a & _).
  pose proof (has_ty_dsubst1 (a :: phi) Gamma t TS1 r Ht) as Htr.
  unfold s1ind_com; fold F; fold A; apply T_com.
  - exact (wf_ty_subst1 _ _ _ _ _ HGd HCd HF).
  - (* The tube: the motive at [t], which is the filling on [α]. *)
    apply T_conv with (ty_subst1 t (ty_dsubst dshift C));
      [exact (T_s1ind _ _ _ _ _ _ HCs Hbs Hls H0s H1s Ht) |].
    exact (TE_sym _ _ _ _ (ty_eq_subst1_arg _ _ _ _ _ _ HGs HCs
      (has_ty_cof_weaken _ _ _ _ _ HF) HFt)).
  - (* The base: the motive at [u], which is the filling at [r]. *)
    unfold A; rewrite ty_dsubst1_motive.
    apply T_conv with (ty_subst1 u C); [exact Hsu |].
    exact (TE_sym _ _ _ _ (ty_eq_subst1_arg _ _ _ _ _ _ HG HC (has_ty_dsubst1 _ _ _ _ r HF) HFb)).
  - (* The tube at [r] is the base on [α]. *)
    rewrite tm_dsubst1_s1ind_tube; unfold A; rewrite ty_dsubst1_motive.
    apply E_conv with (ty_subst1 (tm_dsubst1 r t) C).
    + exact (E_s1ind _ _ _ _ _ _ _ _ _ _ (T_s1ind _ _ _ _ _ _ HCa Hba Hla H0a H1a Htr)
        (TE_refl _ _ _ HCa) (E_refl _ _ _ _ Hba) (E_refl _ _ _ _ Hla) Htu).
    + exact (ty_eq_subst1_arg _ _ _ _ _ _ HGa HCa Htr
        (E_trans _ _ _ _ _ _ Htu (E_sym _ _ _ _ _ HFba))).
Qed.
