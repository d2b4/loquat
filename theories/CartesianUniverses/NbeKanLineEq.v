(** The Kan predicate of C4's completeness model ([ckan_at], NbeKan.v;
    [ckan_line], NbeKanLine.v) as a relation between types (C4's Norm,
    part (n3d8g7d1), docs/plans/c4-norm.md): it is symmetric,
    transitive across a pair of types equal at its level, closed under
    a split of the hypotheses and vacuous under absurd ones. These are
    the closure properties of judgmental equality of types that the
    Kan predicate of a pair must have to serve, at every substitution
    of dimensions and every level ([ckanv]), as the motive of a type
    equality in the semantic rules of composition: validity at every
    substitution of dimensions ([ckv], NbeKanValid.v) is not closed
    under a split. Transitivity at a level asks the two types equal at
    that level; at every level, the predicate at a level below the one
    proved ([ckan_line_cumu], NbeKanLineAll.v) lets it ask them equal
    at some level ([csv]).

    Source: Written here, following C3's NbeKanLineEq.v
    (CartesianCircle), with C4's levels and its premises of composition
    as a relation (NbeKanSelf.v's [ckan_prem_sym], [ckan_prem_trans]),
    through which [ckan_at_trans] is proved; C3's file follows C2's
    NbeKanLineEq.v (CartesianGlue), unchanged, which is written here
    for the judgmental equality of Angiuli, Brunerie, Coquand, Harper,
    Hou (Favonia) and Licata, Syntax and models of Cartesian cubical
    type theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.5 (pp. 440–441), read in the completeness
    model of NbePer.v at judgment level (NbeSemJudg.v).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeKanLineAll,
    CartesianUniverses.NbeKanSelf, CartesianUniverses.NbeKanIcomPrem,
    CartesianUniverses.NbeKanValidDsubst, CartesianUniverses.NbeSubst,
    CartesianUniverses.ContextLaws,
    CartesianInterval.Decision, CartesianInterval.InstanceLaws,
    CartesianInterval.StageDecisions, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianInterval Require Import Decision InstanceLaws StageDecisions.
From Loquat.CartesianUniverses Require Export NbeKanLineAll.
From Loquat.CartesianUniverses Require Import NbeKanSelf NbeKanIcomPrem NbeKanValidDsubst NbeSubst ContextLaws.
Import ListNotations.

(** * Transitivity at a stage *)

(** Transitivity takes the middle line at the right side's
    environment, Kan with the right line, and its equality with the
    left line along the line. *)
Lemma ckan_at_trans l A A' A'' rho rho' delta : cereg rho -> cereg rho' ->
  (forall sigma x, cteq l A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
     A' (cenv_shift sigma rho') (dscons x (dcomp sigma delta))) ->
  ckan_at l A A' rho rho' delta -> ckan_at l A' A'' rho' rho' delta -> ckan_at l A A'' rho rho' delta.
Proof.
  intros G G' HA K1 K2 r r1 r' r1' a a' t t' b b' Er Er' Ea HL Hb Ht Htb.
  assert (P1 : ckan_prem l A A' rho rho' delta r r1 r' r1' a a' t t' b b')
    by exact (conj Er (conj Er' (conj Ea (conj HA (conj Hb (conj Ht Htb)))))).
  assert (P : ckan_prem l A A'' rho rho' delta r r1 r' r1' a a' t t' b b')
    by exact (conj Er (conj Er' (conj Ea (conj HL (conj Hb (conj Ht Htb)))))).
  destruct (K1 _ _ _ _ _ _ _ _ _ _ Er Er' Ea HA Hb Ht Htb) as (C1 & C2 & C3).
  split; [| exact (conj C2 C3)].
  pose proof (ckan_prem_trans _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G' G G'
    (ckan_prem_sym _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G G' P1) P) as (E1 & E2 & E3 & E4 & E5 & E6 & E7).
  destruct (K2 _ _ _ _ _ _ _ _ _ _ E1 E2 E3 E4 E5 E6 E7) as (D1 & _).
  rewrite <- Er' in D1; refine (cper_trans _ _ _ _ _ _ G C1 _).
  exact (proj2 (cper_teq _ _ _ _ _ _ _ _ _ G G'
    (ckan_prem_line _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dsubst delta r') G G' P1)) D1).
Qed.

(** * Symmetry and transitivity along lines *)

Lemma ckan_line_sym phi Gamma l A A' : csem_ctx phi Gamma -> ckan_line phi Gamma l A A' ->
  ckan_line phi Gamma l A' A.
Proof.
  intros HG K delta tau rho tau' rho' G G' Hphi Hs.
  apply (ckan_at_sym _ _ _ _ _ _ G' G).
  apply K; [exact G' | exact G | exact Hphi |].
  intros sigma x; apply (csub_per_sym _ _ (csem_ctx_csctx _ _ _ HG (Hphi sigma x)));
    [exact (cereg_shift _ _ G) | exact (cereg_shift _ _ G') | exact (Hs sigma x)].
Qed.

Lemma ckan_line_trans phi Gamma l A A' A'' : csem_ctx phi Gamma -> csem_ty_lvl phi Gamma l A A' ->
  ckan_line phi Gamma l A A' -> ckan_line phi Gamma l A' A'' -> ckan_line phi Gamma l A A''.
Proof.
  intros HG HA K1 K2 delta tau rho tau' rho' G G' Hphi Hs.
  apply (ckan_at_trans _ _ (ty_subst tau' A')); [exact G | exact G' | | exact (K1 _ _ _ _ _ G G' Hphi Hs) |].
  - intros sigma x; exact (HA _ _ _ _ _ (Hphi sigma x) (cereg_shift _ _ G) (cereg_shift _ _ G') (Hs sigma x)).
  - apply K2; [exact G' | exact G' | exact Hphi |].
    intros sigma x; exact (csub_per_refl_r _ _ _ _ _ _ (csem_ctx_csctx _ _ _ HG (Hphi sigma x))
      (cereg_shift _ _ G) (cereg_shift _ _ G') (Hs sigma x)).
Qed.

(** * Splits and absurd hypotheses *)

Lemma ckan_line_split phi Gamma l A A' a b : entails phi (cor a b) ->
  ckan_line (a :: phi) Gamma l A A' -> ckan_line (b :: phi) Gamma l A A' -> ckan_line phi Gamma l A A'.
Proof.
  intros Hab Ka Kb delta tau rho tau' rho' G G' Hs Hsub.
  destruct (line_split _ _ _ _ Hab Hs) as [H | H]; [apply Ka | apply Kb]; assumption.
Qed.

Lemma ckan_line_absurd phi Gamma l A A' : entails phi cbot -> ckan_line phi Gamma l A A'.
Proof. intros H delta tau rho tau' rho' _ _ Hs _; exfalso; exact (sat_absurd _ _ (Hs dvar (dvar 0)) H). Qed.

(** Stronger hypotheses keep the predicate. *)
Lemma ckan_line_le psi phi Gamma l A A' : cof_le psi phi -> ckan_line phi Gamma l A A' ->
  ckan_line psi Gamma l A A'.
Proof.
  intros L K delta tau rho tau' rho' G G' Hs; apply K; [exact G | exact G' |].
  intros sigma x; exact (sat_cof_le _ _ _ L (Hs sigma x)).
Qed.

(** * At every substitution of dimensions and level *)

Definition ckanv (phi : list cof) (Gamma : list ty) (A A' : ty) : Prop :=
  forall zeta l, ckan_line (map (csubst zeta) phi) (dctx zeta Gamma) l (ty_dsubst zeta A) (ty_dsubst zeta A').

(** A valid pair is Kan at every substitution of dimensions and level,
    where the Kan clause glues along the stages and the clauses of the
    [com_u] codes hold at every level. *)
Lemma ckanv_ckv phi Gamma A A' : (forall j, ukan_stages (teq j)) ->
  (forall j rho rho' delta, cereg rho -> cereg rho' -> cuhyps_kan j rho rho' delta) ->
  ckv phi Gamma A A' -> ckanv phi Gamma A A'.
Proof. intros S C K zeta l; exact (ckan_line_ckv S C _ _ _ _ _ (ckv_dsubst _ _ _ _ _ K)). Qed.

Lemma ckanv_sym phi Gamma A A' : csv phi Gamma A A' -> ckanv phi Gamma A A' -> ckanv phi Gamma A' A.
Proof. intros H K zeta l; exact (ckan_line_sym _ _ _ _ _ (proj1 (H zeta)) (K zeta l)). Qed.

(** Transitivity at a level above the one at which the middle pair is
    equal, and so at every level. *)
Lemma ckanv_trans phi Gamma A A' A'' : csv phi Gamma A A' -> ckanv phi Gamma A A' ->
  ckanv phi Gamma A' A'' -> ckanv phi Gamma A A''.
Proof.
  intros H K K' zeta l; destruct (H zeta) as (HG & lv & HA).
  apply (ckan_line_cumu _ _ l (max l lv)); [lia |].
  apply (ckan_line_trans _ _ _ _ (ty_dsubst zeta A')); [exact HG | | apply K | apply K'].
  apply (csem_ty_lvl_cumu _ _ lv); [lia | exact HA].
Qed.

Lemma ckanv_split phi Gamma A A' a b : entails phi (cor a b) ->
  ckanv (a :: phi) Gamma A A' -> ckanv (b :: phi) Gamma A A' -> ckanv phi Gamma A A'.
Proof.
  intros Hab Ka Kb zeta l.
  exact (ckan_line_split _ _ _ _ _ _ _ (entails_subst _ _ Hab zeta) (Ka zeta l) (Kb zeta l)).
Qed.

Lemma ckanv_absurd phi Gamma A A' : entails phi cbot -> ckanv phi Gamma A A'.
Proof. intros H zeta l; exact (ckan_line_absurd _ _ _ _ _ (entails_subst _ _ H zeta)). Qed.

Lemma ckanv_le psi phi Gamma A A' : cof_le psi phi -> ckanv phi Gamma A A' -> ckanv psi Gamma A A'.
Proof. intros L K zeta l; exact (ckan_line_le _ _ _ _ _ _ (cof_le_csubst _ _ zeta L) (K zeta l)). Qed.

(** * Examples *)

(** Under [0 = 1], any two types are Kan against each other. *)
Example ckanv_cbot Gamma A A' : ckanv [cbot] Gamma A A'.
Proof. apply ckanv_absurd, E_hyp, in_eq. Qed.

(** Under [i = 0 ∨ i = 1], a pair Kan on each face is Kan. *)
Example ckanv_ends Gamma A A' :
  ckanv [ceq (dvar 0) d0] Gamma A A' -> ckanv [ceq (dvar 0) d1] Gamma A A' ->
  ckanv [cor (ceq (dvar 0) d0) (ceq (dvar 0) d1)] Gamma A A'.
Proof.
  intros K0 K1; apply (ckanv_split _ _ _ _ (ceq (dvar 0) d0) (ceq (dvar 0) d1)); [apply E_hyp, in_eq | |].
  - apply (ckanv_le _ _ _ _ _ (cof_le_incl _ _ (incl_cons (in_eq _ _) (incl_nil_l _))) K0).
  - apply (ckanv_le _ _ _ _ _ (cof_le_incl _ _ (incl_cons (in_eq _ _) (incl_nil_l _))) K1).
Qed.
