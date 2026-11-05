(** The Kan predicate of a pair of types at every substitution of
    dimensions and level ([ckanv], NbeKanLineEq.v) at each type former
    of C4 that C3 has, from its parts' predicates (C4's Norm, part
    (n3d8h5), docs/plans/c4-norm.md): the cases of the fundamental
    lemma's motive of a type equality at the congruence rules, and at a
    Glue type on its cofibration. Π, Σ and path types instantiate
    NbeKanLine.v's and NbeKanLinePi.v's cases, at a level above those
    of the families' validity ([ckan_line_cumu]). Two Glue types whose
    cofibrations are equivalent under [φ] follow NbeKanLineGlueAll.v's
    [ckan_line_glue] at a pair rather than at a valid line: along a
    line on which the cofibrations hold, the pair is its [T] parts; off
    them, NbeKanLineGlueOff.v's incoherent composition, whose premises
    ([ic_kan_line]) ask only the parts' semantic equalities and
    predicates. The circle, as bool, needs no parts. The universes and
    the decodings, which C3 lacks, take the Kan clause at the decodings
    and come with the fundamental lemma.

    Source: Written here, following C3's NbeKanLineCong.v
    (CartesianCircle), with C4's levels: the predicate at every level, the
    families' and the Glue types' parts equal at a level, and the
    context's validity, which C4's [ckan_line_pi], [ckan_line_sigma]
    and [ic_kan_line] ask.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanLineEq,
    CartesianUniverses.NbeKanLineAll, CartesianUniverses.NbeKanLinePi,
    CartesianUniverses.NbeKanLineGlueAll,
    CartesianUniverses.NbeKanLineGlueOff, CartesianUniverses.NbeKanLineGlue,
    CartesianUniverses.NbeKanLineUniv, CartesianUniverses.NbeKanGlueOn,
    CartesianUniverses.NbeKanSelf,
    CartesianUniverses.NbeSemMotive, CartesianUniverses.NbeSemJudg,
    CartesianUniverses.ContextLaws, CartesianUniverses.SyntaxLaws,
    CartesianUniverses.Equivalences, CartesianUniverses.ComGlueLaws,
    CartesianInterval.Decision, CartesianInterval.InstanceLaws,
    CartesianInterval.StageDecisions, CartesianInterval.Stability,
    CartesianInterval.Stages, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianInterval Require Import Decision InstanceLaws StageDecisions Stability Stages.
From Loquat.CartesianUniverses Require Export NbeKanLineEq.
From Loquat.CartesianUniverses Require Import NbeKanLineAll NbeKanLinePi NbeKanLineGlueAll NbeKanLineGlueOff
  NbeKanLineGlue NbeKanLineUniv NbeKanGlueOn NbeKanSelf NbeSemMotive NbeSemJudg ContextLaws SyntaxLaws
  Equivalences.
From Loquat.CartesianUniverses Require ComGlueLaws.
Import ListNotations.

(** * Instances *)

(** A pair Kan at every substitution of dimensions is Kan at every
    instance of an instance. *)
Lemma ckanv_inst phi Gamma l A A' zeta' zeta : ckanv phi Gamma A A' ->
  ckan_line (map (csubst zeta') (map (csubst zeta) phi)) (map (ty_dsubst zeta') (dctx zeta Gamma)) l
    (ty_dsubst zeta' (ty_dsubst zeta A)) (ty_dsubst zeta' (ty_dsubst zeta A')).
Proof. intros K; rewrite map_csubst_comp, dctx_comp, !ty_dsubst_comp; exact (K _ l). Qed.

(** A Kan pair stays Kan after any substitution of dimensions. *)
Lemma ckanv_dsubst zeta phi Gamma A A' : ckanv phi Gamma A A' ->
  ckanv (map (csubst zeta) phi) (dctx zeta Gamma) (ty_dsubst zeta A) (ty_dsubst zeta A').
Proof. intros K zeta' l; exact (ckanv_inst _ _ l _ _ zeta' zeta K). Qed.

(** * Booleans, the circle, Π, Σ and path types *)

Lemma ckanv_bool phi Gamma : ckanv phi Gamma TBool TBool.
Proof. intros zeta l; exact (ckan_line_bool _ _ _). Qed.

Lemma ckanv_s1 phi Gamma : ckanv phi Gamma TS1 TS1.
Proof. intros zeta l; exact (ckan_line_s1 _ _ _). Qed.

Lemma ckanv_pi phi Gamma A B A' B' : csv phi Gamma A A' -> ckanv phi Gamma A A' ->
  ckanv phi (A :: Gamma) B B' -> csv phi (A :: Gamma) B B -> csv phi (A' :: Gamma) B' B' ->
  ckanv phi Gamma (TPi A B) (TPi A' B').
Proof.
  intros HA KA KB HB HB' zeta l; cbn [ty_dsubst].
  destruct (HB zeta) as (_ & lB & LB); destruct (HB' zeta) as (_ & lB' & LB').
  apply (ckan_line_cumu _ _ l (max l (max lB lB'))); [lia |].
  apply ckan_line_pi; [exact (proj1 (HA zeta)) | exact (ckanv_inst _ _ _ _ _ _ _ KA) | exact (KB zeta _) | |].
  - apply (csem_ty_lvl_cumu _ _ lB); [lia | exact LB].
  - apply (csem_ty_lvl_cumu _ _ lB'); [lia | exact LB'].
Qed.

Lemma ckanv_sigma phi Gamma A B A' B' : csv phi Gamma A A' -> ckanv phi Gamma A A' ->
  ckanv phi (A :: Gamma) B B' -> csv phi (A :: Gamma) B B -> csv phi (A' :: Gamma) B' B' ->
  ckanv phi Gamma (TSigma A B) (TSigma A' B').
Proof.
  intros HA KA KB HB HB' zeta l; cbn [ty_dsubst].
  destruct (HB zeta) as (_ & lB & LB); destruct (HB' zeta) as (_ & lB' & LB').
  apply (ckan_line_cumu _ _ l (max l (max lB lB'))); [lia |].
  apply ckan_line_sigma; [exact (proj1 (HA zeta)) | exact (KA zeta _) | exact (ckanv_inst _ _ _ _ _ _ _ KA) |
    exact (KB zeta _) | |].
  - apply (csem_ty_lvl_cumu _ _ lB); [lia | exact LB].
  - apply (csem_ty_lvl_cumu _ _ lB'); [lia | exact LB'].
Qed.

Lemma ckanv_path phi Gamma A A' a0 a1 a0' a1' : ckanv (cshift_ctx phi) (dshift_ctx Gamma) A A' ->
  ckanv phi Gamma (TPath A a0 a1) (TPath A' a0' a1').
Proof.
  intros K zeta l; cbn [ty_dsubst]; apply ckan_line_path.
  rewrite cshift_ctx_dsubst, dshift_ctx_dsubst; exact (ckanv_inst _ _ _ _ _ _ _ K).
Qed.

(** * A Glue type on its cofibration *)

Lemma ckan_line_glue_face_r phi Gamma l A a T f B : entails phi a -> ckan_line phi Gamma l A T ->
  ckan_line phi Gamma l A (TGlue a T f B).
Proof.
  intros Ha K delta tau rho tau' rho' G G' Hs Ht.
  apply (ckan_at_head_eq _ _ (ty_subst tau' T) _ _ _ _ G G'); [| exact (K _ _ _ _ _ G G' Hs Ht)].
  cbn [ty_subst ty_head_line]; rewrite (decide_call_entails _ _ _ Hs Ha); reflexivity.
Qed.

Lemma ckan_line_glue_face_l phi Gamma l A a T f B : entails phi a -> ckan_line phi Gamma l T A ->
  ckan_line phi Gamma l (TGlue a T f B) A.
Proof.
  intros Ha K delta tau rho tau' rho' G G' Hs Ht.
  apply ckan_at_sym; [exact G' | exact G |].
  apply (ckan_at_head_eq _ _ (ty_subst tau T) _ _ _ _ G' G).
  - cbn [ty_subst ty_head_line]; rewrite (decide_call_entails _ _ _ Hs Ha); reflexivity.
  - exact (ckan_at_sym _ _ _ _ _ _ G G' (K _ _ _ _ _ G G' Hs Ht)).
Qed.

Lemma ckanv_glue_face_r phi Gamma A a T f B : entails phi a -> ckanv phi Gamma A T ->
  ckanv phi Gamma A (TGlue a T f B).
Proof.
  intros Ha K zeta l; cbn [ty_dsubst].
  exact (ckan_line_glue_face_r _ _ _ _ _ _ _ _ (entails_subst _ _ Ha zeta) (K zeta l)).
Qed.

Lemma ckanv_glue_face_l phi Gamma A a T f B : entails phi a -> ckanv phi Gamma T A ->
  ckanv phi Gamma (TGlue a T f B) A.
Proof.
  intros Ha K zeta l; cbn [ty_dsubst].
  exact (ckan_line_glue_face_l _ _ _ _ _ _ _ _ (entails_subst _ _ Ha zeta) (K zeta l)).
Qed.

(** * Two Glue types *)

(** Two Glue types with equivalent cofibrations, whose parts are equal
    at the level and Kan, are Kan along a line at the level: on their
    cofibrations as their [T] parts, off them by the incoherent
    composition. *)
Theorem ckan_line_glue_cong phi Gamma l a T f B a' T' f' B' : csem_ctx phi Gamma ->
  entails (a :: phi) a' -> entails (a' :: phi) a ->
  csem_ty_lvl (a :: phi) Gamma l T T' -> csem_ty_lvl phi Gamma l B B' ->
  csem_tm_eq (a :: phi) Gamma f f' (equiv T B) ->
  ckanv (a :: phi) Gamma T T' -> ckanv phi Gamma B B' ->
  ckan_line phi Gamma l (TGlue a T f B) (TGlue a' T' f' B').
Proof.
  intros HC E1 E2 LT LB Hf KT KB delta tau rho tau' rho' G G' Hs Ht.
  destruct (decide [] (csubst delta (call a))) eqn:Hca.
  - (* The cofibration holds along the line at the stage. *)
    assert (Hs1 : forall sigma x, Instances.sat (dscons x (dcomp sigma delta)) (a :: phi)).
    { intros sigma x; apply Instances.sat_cons; [exact (Hs sigma x) |].
      exact (decide_sound _ _ (decide_call_at _ _ sigma x Hca)). }
    cbn [ty_subst]; apply ckan_at_glue_on_l; [exact G | exact G' | exact Hca |].
    apply (ckan_at_head_eq _ _ (ty_subst tau' T') _ _ _ _ G G');
      [| exact (ckan_line_dvar _ _ _ _ _ (fun zeta => KT zeta l) _ _ _ _ _ G G' Hs1 Ht)].
    cbn [ty_subst ty_head_line]; rewrite (decide_call_entails _ _ _ Hs1 E1); reflexivity.
  - (* Neither cofibration holds along the line at the stage. *)
    apply ckan_at_head_r; [exact G | exact G' |]; cbn [ty_subst ty_head_line].
    destruct (decide [] (csubst delta (call a'))) eqn:Hca'.
    { assert (Hs1 : forall sigma x, Instances.sat (dscons x (dcomp sigma delta)) (a' :: phi)).
      { intros sigma x; apply Instances.sat_cons; [exact (Hs sigma x) |].
        exact (decide_sound _ _ (decide_call_at _ _ sigma x Hca')). }
      rewrite (decide_call_entails _ _ _ Hs1 E2) in Hca; discriminate. }
    apply (ckan_at_glue_glue_valid phi Gamma _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' Hs Ht E1 E2 LB Hf).
    + exact (ckan_line_dvar _ _ _ _ _ (fun zeta => KT zeta l)).
    + exact (KT (dup dshift) l).
    + exact (ic_kan_line _ _ _ _ _ _ _ G G' Hs Ht HC _ _ _ _ _ _ _ _ _ LT LB (fun zeta => KT zeta l)
        (fun zeta => KB zeta l)).
    + intros s _; destruct (line_shift _ _ _ _ _ _ _ G G' Hs Ht HC s) as (Hs1 & Ht1).
      exact (ic_kan_line _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G') Hs1 Ht1 HC
        _ _ _ _ _ _ _ _ _ LT LB (fun zeta => KT zeta l) (fun zeta => KB zeta l)).
Qed.

Theorem ckanv_glue phi Gamma a T f B a' T' f' B' : csem_ctx phi Gamma ->
  entails (a :: phi) a' -> entails (a' :: phi) a -> csv (a :: phi) Gamma T T' -> csv phi Gamma B B' ->
  (forall zeta, csem_tm_eq (map (csubst zeta) (a :: phi)) (dctx zeta Gamma) (tm_dsubst zeta f)
     (tm_dsubst zeta f') (ty_dsubst zeta (equiv T B))) ->
  ckanv (a :: phi) Gamma T T' -> ckanv phi Gamma B B' ->
  ckanv phi Gamma (TGlue a T f B) (TGlue a' T' f' B').
Proof.
  intros HC E1 E2 HT HB Hf KT KB zeta l; cbn [ty_dsubst].
  destruct (HT zeta) as (_ & lT & LT); destruct (HB zeta) as (HCz & lB & LB).
  apply (ckan_line_cumu _ _ l (max l (max lT lB))); [lia |].
  apply ckan_line_glue_cong; [exact HCz | exact (entails_subst _ _ E1 zeta) | exact (entails_subst _ _ E2 zeta) |
    apply (csem_ty_lvl_cumu _ _ lT); [lia | exact LT] | apply (csem_ty_lvl_cumu _ _ lB); [lia | exact LB] | | |].
  - rewrite <- ComGlueLaws.ty_dsubst_equiv; exact (Hf zeta).
  - exact (ckanv_dsubst zeta _ _ _ _ KT).
  - exact (ckanv_dsubst zeta _ _ _ _ KB).
Qed.

(** * Examples *)

(** A Glue type on [i = 0] whose [T] is [bool] is Kan against [bool]
    under [i = 0], on either side. *)
Example ckanv_glue_bool Gamma f B :
  ckanv [ceq (dvar 0) d0] Gamma (TGlue (ceq (dvar 0) d0) TBool f B) TBool /\
  ckanv [ceq (dvar 0) d0] Gamma TBool (TGlue (ceq (dvar 0) d0) TBool f B).
Proof.
  split; [apply ckanv_glue_face_l | apply ckanv_glue_face_r]; try apply ckanv_bool; apply E_hyp, in_eq.
Qed.
