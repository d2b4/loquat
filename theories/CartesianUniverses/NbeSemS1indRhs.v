(** The right side of the rule [E_s1ind_com] of C4's Typing.v,
    Typing.v's [s1ind_com], in the completeness model, from the
    premises of [T_s1ind] and those of [T_com] at the circle, each
    valid at every substitution of dimensions as the motives of the
    fundamental lemma (NbeFundMotive.v) give them. Its line, the
    motive at the filler, is valid by NbeValidDeep.v's [cv_ty_subst1]
    and NbeSemFill.v's [cv_has_fill] ([s1r_line]); its tube, the
    [s1ind] of the tube at the motive at the tube, is moved to the
    line by NbeSemFill.v's [cv_fill_tube] ([s1r_tube]), its base to the
    line at [r] by [cv_fill_base] ([s1r_base]), so the right side is
    typed at the motive at the composition ([cv_has_s1ind_com]). Along
    a trivial direction and where the cofibration holds, both sides
    equal the [s1ind] of the base or of the tube at the target, by
    NbeSemCom.v's [csem_com_refl] and [csem_com_tube] at both lines
    ([cv_s1ind_com_refl], [cv_s1ind_com_tube]). The rules of
    composition and of [s1ind], the conversion along the motive, and
    the action of substitutions of dimensions and of weakening on the
    judgments valid at every substitution are stated first.

    Source: Written here, following C3's NbeSemS1indRhs.v (CartesianCircle),
    unchanged but for the premise of NbeSemCom.v's rules, here
    NbeKanUGlueOff.v's [cuhyps_kan_all], and NbeFundMotive.v's
    [ckanv_of_ckv]
    (part (n3d8d4b4e) of C4's Norm, docs/plans/c4-norm.md).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeSemFill,
    CartesianUniverses.NbeSemS1indCong, CartesianUniverses.NbeKanUGlueOff,
    CartesianUniverses.CircleTyping, CartesianUniverses.NbeValidSubst,
    CartesianUniverses.NbeKanValidDsubst, CartesianUniverses.NbeKanLineEq,
    CartesianUniverses.Induction, CartesianUniverses.ContextLaws,
    CartesianUniverses.DimStability, CartesianInterval.Stability,
    CartesianInterval.Entailment, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Stability Entailment.
From Loquat.CartesianUniverses Require Export NbeSemFill NbeSemS1indCong.
From Loquat.CartesianUniverses Require Import NbeKanUGlueOff CircleTyping NbeValidSubst NbeKanValidDsubst NbeKanLineEq Induction ContextLaws
  DimStability.

(** * Judgments valid at every substitution of dimensions *)

(** Such a judgment holds at every substitution of dimensions, and
    under a stronger context of cofibrations. *)
Lemma cv_eq_dsubst zeta phi Gamma t u A : cv_eq phi Gamma t u A ->
  cv_eq (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta t) (tm_dsubst zeta u) (ty_dsubst zeta A).
Proof.
  intros H z; rewrite dctx_comp, !tm_dsubst_comp, ty_dsubst_comp, map_map,
    (map_ext _ _ (Syntax.csubst_comp z zeta)); apply H.
Qed.

Lemma cv_eq_le psi phi Gamma t u A : Stability.cof_le psi phi -> cv_eq phi Gamma t u A -> cv_eq psi Gamma t u A.
Proof. intros Hle H zeta; exact (csem_tm_le _ _ _ _ _ _ (Stability.cof_le_csubst _ _ zeta Hle) (H zeta)). Qed.

(** The rules of composition, at every substitution of dimensions. *)
Section Com.

Local Hint Resolve cuhyps_kan_all : core.

Variables (phi : list cof) (Gamma : list ty) (A : ty) (r r' : dim) (a : cof) (t b : tm).
Hypotheses (KA : cv_ty (cshift_ctx phi) (dshift_ctx Gamma) A)
  (Ht : cv_has (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t A)
  (Hb : cv_has phi Gamma b (ty_dsubst1 r A))
  (Htb : cv_eq (a :: phi) Gamma (tm_dsubst1 r t) b (ty_dsubst1 r A)).

Lemma cv_com : cv_has phi Gamma (com A r r' a t b) (ty_dsubst1 r' A).
Proof. pose proof (ckv_dc_line _ _ _ _ (proj1 KA)) as KA'; csem csem_com. Qed.

Lemma cv_com_refl : Entailment.entails phi (ceq r r') -> cv_eq phi Gamma (com A r r' a t b) b (ty_dsubst1 r' A).
Proof. intros Hr; pose proof (ckv_dc_line _ _ _ _ (proj1 KA)) as KA'; csem csem_com_refl. Qed.

Lemma cv_com_tube : Entailment.entails phi a ->
  cv_eq phi Gamma (com A r r' a t b) (tm_dsubst1 r' t) (ty_dsubst1 r' A).
Proof. intros Ha; pose proof (ckv_dc_line _ _ _ _ (proj1 KA)) as KA'; csem csem_com_tube. Qed.

End Com.

(** The [s1ind] of two equal scrutinees. *)
Lemma cv_s1ind phi Gamma C b l x x' :
  cv_ty phi (TS1 :: Gamma) C ->
  cv_has phi Gamma b (ty_subst1 tbase C) ->
  cv_has (cshift_ctx phi) (dshift_ctx Gamma) l (ty_subst1 (tloop (dvar 0)) (ty_dshift C)) ->
  cv_eq phi Gamma (tm_dsubst1 d0 l) b (ty_subst1 tbase C) ->
  cv_eq phi Gamma (tm_dsubst1 d1 l) b (ty_subst1 tbase C) ->
  cv_eq phi Gamma x x' TS1 ->
  cv_eq phi Gamma (s1ind C b l x) (s1ind C b l x') (ty_subst1 x C).
Proof.
  intros HC Hb Hl H0 H1 Hx zeta; pose proof (cv_ty_dsubst zeta _ _ _ HC) as (K & _); cbn [map] in K.
  pose proof (Hl (dup zeta)) as L; specialize (Hb zeta); specialize (H0 zeta); specialize (H1 zeta);
    specialize (Hx zeta); dnorm.
  rewrite <- cshift_ctx_dsubst, <- dshift_ctx_dsubst in L.
  exact (csem_s1ind _ _ _ _ _ _ _ _ _ _ (ckv_csv _ _ _ _ K) (ckanv_of_ckv _ _ _ _ K) Hb L H0 H1 Hx).
Qed.

(** Equal terms at the motive at equal scrutinees. *)
Lemma cv_eq_motive phi Gamma C x x' v w :
  cv_ty phi (TS1 :: Gamma) C -> cv_eq phi Gamma x x' TS1 ->
  cv_eq phi Gamma v w (ty_subst1 x C) -> cv_eq phi Gamma v w (ty_subst1 x' C).
Proof.
  intros HC Hx H zeta; pose proof (ckv_csv _ _ _ _ (proj1 HC) zeta) as K; specialize (Hx zeta);
    specialize (H zeta); dnorm.
  exact (csem_tm_conv _ _ _ _ _ _ H (csem_ty_subst1_eq _ _ _ _ _ _ _ K Hx)).
Qed.

(** * The right side *)

Section Rhs.

(** The premises of [T_s1ind], and those of [T_com] at the circle as
    NbeFundMotive.v's [ccom_coh] states them. *)
Variables (phi : list cof) (Gamma : list ty) (C : ty) (b l : tm) (r r' : dim) (a : cof) (t u : tm).
Hypotheses (HC : cv_ty phi (TS1 :: Gamma) C) (Hb : cv_has phi Gamma b (ty_subst1 tbase C))
  (Hl : cv_has (cshift_ctx phi) (dshift_ctx Gamma) l (ty_subst1 (tloop (dvar 0)) (ty_dshift C)))
  (H0 : cv_eq phi Gamma (tm_dsubst1 d0 l) b (ty_subst1 tbase C))
  (H1 : cv_eq phi Gamma (tm_dsubst1 d1 l) b (ty_subst1 tbase C)).
Hypotheses (KS : cv_ty (cshift_ctx phi) (dshift_ctx Gamma) TS1)
  (Ht : cv_has (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) t TS1)
  (Hu : cv_has phi Gamma u (ty_dsubst1 r TS1))
  (Htu : cv_eq (a :: phi) Gamma (tm_dsubst1 r t) u (ty_dsubst1 r TS1)).

Local Notation F := (fill TS1 r a t u).
Local Notation A := (ty_subst1 (fill TS1 r a t u) (ty_dshift C)).
Local Notation tube := (s1ind (ty_dshift C) (tm_dshift b) (tm_dsubst (dup dshift) l) t).

(** The line of [s1ind_com], its tube, its base and their
    coherence. *)
Lemma s1r_line : cv_ty (cshift_ctx phi) (dshift_ctx Gamma) A.
Proof.
  apply cv_ty_subst1 with TS1; [intros zeta; exact (cv_has_fill _ _ _ _ _ _ _ KS Ht Hu Htu zeta) |].
  exact (cv_ty_dsubst dshift _ _ _ HC).
Qed.

Lemma s1r_tube : cv_has (cshift a :: cshift_ctx phi) (dshift_ctx Gamma) tube A.
Proof.
  pose proof (Stability.cof_le_tl (cshift_ctx phi) (cshift a)) as Le.
  pose proof (cv_ty_le _ _ _ _ Le (cv_ty_dsubst dshift _ _ _ HC)) as CS.
  apply cv_eq_motive with t; [exact CS | apply cv_eq_sym, (cv_fill_tube _ _ _ _ _ _ _ KS Ht Hu Htu) |].
  apply cv_s1ind; [exact CS | | | | | exact Ht].
  - apply (cv_eq_le _ _ _ _ _ _ Le); pose proof (cv_eq_dsubst dshift _ _ _ _ _ Hb) as B; dnorm; exact B.
  - apply (cv_eq_le _ _ _ _ _ _ (Stability.cof_le_shift _ _ Le)).
    pose proof (cv_eq_dsubst (dup dshift) _ _ _ _ _ Hl) as L; dnorm.
    rewrite <- cshift_ctx_dsubst, <- dshift_ctx_dsubst in L; exact L.
  - apply (cv_eq_le _ _ _ _ _ _ Le); pose proof (cv_eq_dsubst dshift _ _ _ _ _ H0) as B; dnorm; exact B.
  - apply (cv_eq_le _ _ _ _ _ _ Le); pose proof (cv_eq_dsubst dshift _ _ _ _ _ H1) as B; dnorm; exact B.
Qed.

Lemma s1r_base : cv_has phi Gamma (s1ind C b l u) (ty_dsubst1 r A).
Proof.
  rewrite ty_dsubst1_motive; apply cv_eq_motive with u; [exact HC | |].
  - exact (cv_eq_sym _ _ _ _ _ (cv_fill_base _ _ _ _ _ _ _ KS Ht Hu Htu)).
  - exact (cv_s1ind _ _ _ _ _ _ _ HC Hb Hl H0 H1 Hu).
Qed.

Lemma s1r_coh : cv_eq (a :: phi) Gamma (tm_dsubst1 r tube) (s1ind C b l u) (ty_dsubst1 r A).
Proof.
  pose proof (Stability.cof_le_tl phi a) as Le; pose proof (cv_ty_le _ _ _ _ Le HC) as HCa.
  rewrite tm_dsubst1_s1ind_tube, ty_dsubst1_motive; apply cv_eq_motive with (tm_dsubst1 r t); [exact HCa | |].
  - exact (cv_eq_trans _ _ _ _ _ _ Htu
      (cv_eq_sym _ _ _ _ _ (cv_eq_le _ _ _ _ _ _ Le (cv_fill_base _ _ _ _ _ _ _ KS Ht Hu Htu)))).
  - exact (cv_s1ind _ _ _ _ _ _ _ HCa (cv_eq_le _ _ _ _ _ _ Le Hb)
      (cv_eq_le _ _ _ _ _ _ (Stability.cof_le_shift _ _ Le) Hl) (cv_eq_le _ _ _ _ _ _ Le H0)
      (cv_eq_le _ _ _ _ _ _ Le H1) Htu).
Qed.

(** The right side, typed at the motive at the composition. *)
Theorem cv_has_s1ind_com : cv_has phi Gamma (s1ind_com C b l r r' a t u) (ty_subst1 (com TS1 r r' a t u) C).
Proof.
  pose proof (cv_com _ _ _ _ r' _ _ _ s1r_line s1r_tube s1r_base s1r_coh) as H.
  rewrite ty_dsubst1_motive, fill_dsubst1 in H; exact H.
Qed.

(** Along a trivial direction, both sides are the [s1ind] of the
    base. *)
Theorem cv_s1ind_com_refl : Entailment.entails phi (ceq r r') ->
  cv_eq phi Gamma (s1ind C b l (com TS1 r r' a t u)) (s1ind_com C b l r r' a t u)
    (ty_subst1 (com TS1 r r' a t u) C).
Proof.
  intros Hr; pose proof (cv_com_refl _ _ _ _ _ _ _ _ s1r_line s1r_tube s1r_base s1r_coh Hr) as R.
  rewrite ty_dsubst1_motive, fill_dsubst1 in R.
  pose proof (cv_com_refl _ _ _ _ _ _ _ _ KS Ht Hu Htu Hr) as L.
  exact (cv_eq_trans _ _ _ _ _ _ (cv_s1ind _ _ _ _ _ _ _ HC Hb Hl H0 H1 L) (cv_eq_sym _ _ _ _ _ R)).
Qed.

(** Where the cofibration holds, both sides are the [s1ind] of the
    tube at the target. *)
Theorem cv_s1ind_com_tube : Entailment.entails phi a ->
  cv_eq phi Gamma (s1ind C b l (com TS1 r r' a t u)) (s1ind_com C b l r r' a t u)
    (ty_subst1 (com TS1 r r' a t u) C).
Proof.
  intros Ha; pose proof (cv_com_tube _ _ _ _ r' _ _ _ s1r_line s1r_tube s1r_base s1r_coh Ha) as R.
  rewrite tm_dsubst1_s1ind_tube, ty_dsubst1_motive, fill_dsubst1 in R.
  pose proof (cv_com_tube _ _ _ _ r' _ _ _ KS Ht Hu Htu Ha) as L.
  exact (cv_eq_trans _ _ _ _ _ _ (cv_s1ind _ _ _ _ _ _ _ HC Hb Hl H0 H1 L) (cv_eq_sym _ _ _ _ _ R)).
Qed.

End Rhs.
