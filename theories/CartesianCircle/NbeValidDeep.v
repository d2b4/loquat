(** The motive of a well-formed type in C3's fundamental lemma
    ([cv_ty]): validity at every substitution of dimensions ([ckv],
    NbeKanValid.v) together with [cvt], which asks every Glue type in
    the type, at every depth, for its parts: its [T] valid under its
    cofibration, its [B] valid, and its [f] an equivalence at every
    substitution of dimensions. [ckv] reads a Glue type whose
    cofibration holds under [φ] as its [T], and so drops its [B] and
    [f]; [unglue] at such a type has type [B], and the equation of
    composition at a Glue line reads [f] (NbeSemComGlue.v). The laws
    follow [ckv]'s: monotone in the hypotheses, closed under
    substitutions of terms (weakening and context conversion among
    them) and of dimensions, and the formation rules and their
    inversions.

    Source: Written here, following C2's NbeValidDeep.v
    (CartesianGlue), with the circle's case, after C2's NbeValidSubst.v
    and NbeKanValidDsubst.v for [ckv], as C2's OpenFundamental.v carries
    the computability of a term's type at every depth; for the Glue
    types of Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and
    Licata, Syntax and models of Cartesian cubical type theory,
    Mathematical Structures in Computer Science 31, 2021, published
    version, §2.11 (p. 448).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeValidForm, CartesianCircle.NbeValidSubst,
    CartesianCircle.NbeKanValidDsubst, CartesianCircle.NbeSemEquiv,
    CartesianCircle.ContextLaws, CartesianCircle.ComGlueLaws,
    CartesianCircle.SyntaxLaws, CartesianInterval.Entailment,
    CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stability.
From Loquat.CartesianInterval Require Entailment.
From Loquat.CartesianCircle Require Export NbeValidForm.
From Loquat.CartesianCircle Require Import NbeValidSubst NbeKanValidDsubst NbeSemEquiv ContextLaws
  ComGlueLaws SyntaxLaws.
Import ListNotations.

(** * The motive *)

Fixpoint cvt (phi : list cof) (Gamma : list ty) (A : ty) {struct A} : Prop :=
  match A with
  | TBool | TS1 => True
  | TPi A B | TSigma A B => cvt phi Gamma A /\ cvt phi (A :: Gamma) B
  | TPath A _ _ => cvt (cshift_ctx phi) (dshift_ctx Gamma) A
  | TGlue a T f B =>
      ckv (a :: phi) Gamma T T /\ cvt (a :: phi) Gamma T /\ ckv phi Gamma B B /\ cvt phi Gamma B /\
      (forall zeta, csem_tm_eq (map (csubst zeta) (a :: phi)) (dctx zeta Gamma)
         (tm_dsubst zeta f) (tm_dsubst zeta f) (ty_dsubst zeta (equiv T B)))
  end.

Definition cv_ty (phi : list cof) (Gamma : list ty) (A : ty) : Prop :=
  ckv phi Gamma A A /\ cvt phi Gamma A.

(** * Hypotheses *)

Lemma cvt_le A : forall psi phi Gamma, cof_le psi phi -> ckv phi Gamma A A -> cvt phi Gamma A ->
  cvt psi Gamma A.
Proof.
  induction A as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1 | a T IHT f B IHB |];
    intros psi phi Gamma Hle K C; cbn [cvt] in C |- *; cbn [ckv ty_head_at] in K.
  - exact I.
  - destruct K as (_ & KA & KB); destruct C as (CA & CB).
    exact (conj (IHA _ _ _ Hle KA CA) (IHB _ _ _ Hle KB CB)).
  - destruct K as (_ & KA & KB); destruct C as (CA & CB).
    exact (conj (IHA _ _ _ Hle KA CA) (IHB _ _ _ Hle KB CB)).
  - exact (IHA _ _ _ (cof_le_shift _ _ Hle) (proj2 K) C).
  - destruct C as (KT & CT & KB & CB & Hf); pose proof (cof_le_cons _ _ a Hle) as Hlea.
    split; [exact (ckv_le _ _ _ _ _ Hlea KT) |]; split; [exact (IHT _ _ _ Hlea KT CT) |].
    split; [exact (ckv_le _ _ _ _ _ Hle KB) |]; split; [exact (IHB _ _ _ Hle KB CB) |].
    intros zeta; exact (csem_tm_le _ _ _ _ _ _ (cof_le_csubst _ _ zeta Hlea) (Hf zeta)).
  - exact I.
Qed.

Lemma cv_ty_le psi phi Gamma A : cof_le psi phi -> cv_ty phi Gamma A -> cv_ty psi Gamma A.
Proof. intros Hle (K & C); exact (conj (ckv_le _ _ _ _ _ Hle K) (cvt_le _ _ _ _ Hle K C)). Qed.

(** * Substitutions of terms *)

Lemma cvt_subst B : forall phi Gamma sigma Delta, csem_subst_dc phi Gamma sigma Delta ->
  ckv phi Delta B B -> cvt phi Delta B -> cvt phi Gamma (ty_subst sigma B).
Proof.
  induction B as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1 | a T IHT f B IHB |];
    intros phi Gamma sigma Delta S K C; cbn [cvt ty_subst] in C |- *; cbn [ckv ty_head_at] in K.
  1, 6: exact I.
  1, 2: destruct K as (_ & KA & KB); destruct C as (CA & CB);
    pose proof (ckv_subst _ _ _ _ _ _ S KA) as HA; split; [exact (IHA _ _ _ _ S KA CA) |];
    exact (IHB _ _ _ (A :: Delta)
      (csem_subst_dc_up _ _ _ _ _ S (fun zeta => csem_ty_wf_l _ _ _ _ (ckv_csv _ _ _ _ HA zeta))) KB CB).
  1: exact (IHA _ _ _ _ (csem_subst_dc_dlift _ _ _ _ S) (proj2 K) C).
  destruct C as (KT & CT & KB & CB & Hf).
  pose proof (csem_subst_dc_le _ _ _ _ _ (cof_le_tl phi a) S) as Sa.
  split; [exact (ckv_subst _ _ _ _ _ _ Sa KT) |]; split; [exact (IHT _ _ _ _ Sa KT CT) |].
  split; [exact (ckv_subst _ _ _ _ _ _ S KB) |]; split; [exact (IHB _ _ _ _ S KB CB) |].
  rewrite <- ty_subst_equiv; exact (csem_tm_subst_dc _ _ _ _ _ _ _ Sa Hf).
Qed.

Lemma cv_ty_subst phi Gamma sigma Delta B : csem_subst_dc phi Gamma sigma Delta ->
  cv_ty phi Delta B -> cv_ty phi Gamma (ty_subst sigma B).
Proof.
  intros S (K & C); exact (conj (ckv_subst _ _ _ _ _ _ S K) (cvt_subst _ _ _ _ _ S K C)).
Qed.

Corollary cv_ty_wk phi Gamma A B :
  (forall zeta, csem_wf_ty (map (csubst zeta) phi) (dctx zeta Gamma) (ty_dsubst zeta A)) ->
  cv_ty phi Gamma B -> cv_ty phi (A :: Gamma) (ty_ren S B).
Proof.
  intros HA K; rewrite <- ty_subst_var_ren; refine (cv_ty_subst _ _ _ _ _ _ K); intros zeta.
  refine (csem_subst_sext _ _ _ _ _ _ (csem_subst_wk _ _ _ (HA zeta))); intros n; reflexivity.
Qed.

Corollary cv_ty_ctx_conv phi Gamma A A' B : csv phi Gamma A A' ->
  cv_ty phi (A :: Gamma) B -> cv_ty phi (A' :: Gamma) B.
Proof.
  intros HA K; rewrite <- (ty_subst_id B).
  refine (cv_ty_subst _ _ _ _ _ _ K); intros zeta.
  refine (csem_subst_sext _ _ _ _ _ _ (csem_subst_conv _ _ _ _ (HA zeta))); intros n; reflexivity.
Qed.

Corollary cv_ty_subst1 phi Gamma A B u :
  (forall zeta, csem_has_ty (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta u) (ty_dsubst zeta A)) ->
  cv_ty phi (A :: Gamma) B -> cv_ty phi Gamma (ty_subst1 u B).
Proof.
  intros Hu; apply cv_ty_subst; intros zeta.
  refine (csem_subst_sext _ _ _ _ _ _ (csem_subst_one _ _ _ _ (Hu zeta))); intros [| n]; reflexivity.
Qed.

(** * Substitutions of dimensions *)

Lemma cvt_dsubst A : forall zeta phi Gamma, ckv phi Gamma A A -> cvt phi Gamma A ->
  cvt (map (csubst zeta) phi) (dctx zeta Gamma) (ty_dsubst zeta A).
Proof.
  induction A as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1 | a T IHT f B IHB |];
    intros zeta phi Gamma K C; cbn [cvt ty_dsubst] in C |- *; cbn [ckv ty_head_at] in K.
  1, 6: exact I.
  1, 2: destruct K as (_ & KA & KB); destruct C as (CA & CB);
    exact (conj (IHA _ _ _ KA CA) (IHB _ _ (A :: Gamma) KB CB)).
  1: rewrite cshift_ctx_dsubst, dshift_ctx_dsubst; exact (IHA _ _ _ (proj2 K) C).
  destruct C as (KT & CT & KB & CB & Hf).
  split; [exact (ckv_dsubst _ zeta _ _ _ KT) |]; split; [exact (IHT zeta _ _ KT CT) |].
  split; [exact (ckv_dsubst _ zeta _ _ _ KB) |]; split; [exact (IHB zeta _ _ KB CB) |].
  intros z; change (csubst zeta a :: map (csubst zeta) phi) with (map (csubst zeta) (a :: phi)).
  rewrite dctx_comp, !tm_dsubst_comp, <- ty_dsubst_equiv, ty_dsubst_comp, map_map,
    (map_ext _ _ (Syntax.csubst_comp z zeta)); apply Hf.
Qed.

Lemma cv_ty_dsubst zeta phi Gamma A : cv_ty phi Gamma A ->
  cv_ty (map (csubst zeta) phi) (dctx zeta Gamma) (ty_dsubst zeta A).
Proof. intros (K & C); exact (conj (ckv_dsubst _ zeta _ _ _ K) (cvt_dsubst _ zeta _ _ K C)). Qed.

(** The instance of a valid line at a direction. *)
Lemma cv_ty_dsubst1 phi Gamma A r : cv_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
  cv_ty phi Gamma (ty_dsubst1 r A).
Proof.
  intros K; pose proof (cv_ty_dsubst (dscons r dvar) _ _ _ K) as H.
  rewrite cshift_ctx_dsubst1, dshift_ctx_dsubst1 in H; exact H.
Qed.

(** * Formation and inversion *)

Lemma cv_ty_bool phi Gamma : (forall zeta, csem_ctx (map (csubst zeta) phi) (dctx zeta Gamma)) ->
  cv_ty phi Gamma TBool.
Proof. intros H; exact (conj (ckv_bool _ _ H) I). Qed.

Lemma cv_ty_s1 phi Gamma : (forall zeta, csem_ctx (map (csubst zeta) phi) (dctx zeta Gamma)) ->
  cv_ty phi Gamma TS1.
Proof. intros H; exact (conj (ckv_s1 _ _ H) I). Qed.

Lemma cv_ty_pi phi Gamma A B : cv_ty phi Gamma A -> cv_ty phi (A :: Gamma) B -> cv_ty phi Gamma (TPi A B).
Proof. intros (KA & CA) (KB & CB); exact (conj (ckv_pi _ _ _ _ _ _ KA KB) (conj CA CB)). Qed.

Lemma cv_ty_sigma phi Gamma A B : cv_ty phi Gamma A -> cv_ty phi (A :: Gamma) B ->
  cv_ty phi Gamma (TSigma A B).
Proof. intros (KA & CA) (KB & CB); exact (conj (ckv_sigma _ _ _ _ _ _ KA KB) (conj CA CB)). Qed.

Lemma cv_ty_path phi Gamma A a0 a1 : cv_ty (cshift_ctx phi) (dshift_ctx Gamma) A ->
  (forall zeta, csem_has_ty (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta a0)
     (ty_dsubst zeta (ty_dsubst1 d0 A))) ->
  (forall zeta, csem_has_ty (map (csubst zeta) phi) (dctx zeta Gamma) (tm_dsubst zeta a1)
     (ty_dsubst zeta (ty_dsubst1 d1 A))) ->
  cv_ty phi Gamma (TPath A a0 a1).
Proof. intros (K & C) H0 H1; exact (conj (ckv_path _ _ _ _ _ _ _ _ K H0 H1) C). Qed.

Lemma cv_ty_glue phi Gamma a T f B : cv_ty (a :: phi) Gamma T -> cv_ty phi Gamma B ->
  (forall zeta, csem_has_ty (map (csubst zeta) (a :: phi)) (dctx zeta Gamma)
     (tm_dsubst zeta f) (ty_dsubst zeta (equiv T B))) ->
  cv_ty phi Gamma (TGlue a T f B).
Proof.
  intros (KT & CT) (KB & CB) Hf; split; [| exact (conj KT (conj CT (conj KB (conj CB Hf))))].
  exact (ckv_glue _ _ _ _ _ _ _ _ _ _ (Entailment.entails_head _ _) (Entailment.entails_head _ _) KT KB Hf).
Qed.

Lemma cv_ty_pi_inv phi Gamma A B : cv_ty phi Gamma (TPi A B) ->
  cv_ty phi Gamma A /\ cv_ty phi (A :: Gamma) B.
Proof. intros ((_ & KA & KB) & CA & CB); exact (conj (conj KA CA) (conj KB CB)). Qed.

Lemma cv_ty_sigma_inv phi Gamma A B : cv_ty phi Gamma (TSigma A B) ->
  cv_ty phi Gamma A /\ cv_ty phi (A :: Gamma) B.
Proof. intros ((_ & KA & KB) & CA & CB); exact (conj (conj KA CA) (conj KB CB)). Qed.

Lemma cv_ty_path_inv phi Gamma A a0 a1 : cv_ty phi Gamma (TPath A a0 a1) ->
  cv_ty (cshift_ctx phi) (dshift_ctx Gamma) A.
Proof. intros ((_ & K) & C); exact (conj K C). Qed.

Lemma cv_ty_glue_inv phi Gamma a T f B : cv_ty phi Gamma (TGlue a T f B) ->
  cv_ty (a :: phi) Gamma T /\ cv_ty phi Gamma B /\
  (forall zeta, csem_has_ty (map (csubst zeta) (a :: phi)) (dctx zeta Gamma)
     (tm_dsubst zeta f) (ty_dsubst zeta (equiv T B))).
Proof. intros (_ & KT & CT & KB & CB & Hf); exact (conj (conj KT CT) (conj (conj KB CB) Hf)). Qed.
