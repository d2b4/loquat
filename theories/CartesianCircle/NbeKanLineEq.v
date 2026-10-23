(** The Kan predicate of C3's completeness model ([ckan_at], NbeKan.v;
    [ckan_line], NbeKanLine.v) as a relation between types: it is
    symmetric, transitive across a pair of semantically equal types,
    closed under a split of the hypotheses and vacuous under absurd
    ones. A split [a ∨ b] that holds along a line holds at the line's
    generic point, so [a] or [b] holds along the whole line. These are
    the closure properties of judgmental equality of types (§2.5) that
    the Kan predicate of a pair must have to serve, at every
    substitution of dimensions ([ckanv]), as the motive of a type
    equality in the completeness proof: validity at every substitution
    of dimensions ([ckv], NbeKanValid.v) is not closed under a split,
    and a Glue type's [T] parts, equal under its cofibration, need not
    be valid under the hypotheses alone.

    Source: Written here, following C2's NbeKanLineEq.v (CartesianGlue),
    unchanged; C2's file is written here, for the judgmental equality of
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata, Syntax
    and models of Cartesian cubical type theory, Mathematical Structures
    in Computer Science 31, 2021, published version, §2.5 (pp. 440–441),
    read in the completeness model of NbePer.v at judgment level
    (NbeSemJudg.v).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeKanLineAll, CartesianCircle.NbeKanValidDsubst,
    CartesianCircle.NbeKanGlueOn, CartesianCircle.NbeKanIcomPrem,
    CartesianCircle.NbeLineInstance, CartesianCircle.NbePerShift,
    CartesianCircle.NbeSubst, CartesianCircle.NbeSemJudg, CartesianCircle.ContextLaws,
    CartesianInterval.Decision, CartesianInterval.InstanceLaws,
    CartesianInterval.Stability, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision InstanceLaws Stability.
From Loquat.CartesianCircle Require Export NbeKanLineAll.
From Loquat.CartesianCircle Require Import NbeKanValidDsubst NbeKanGlueOn NbeKanIcomPrem
  NbeLineInstance NbePerShift NbeSubst NbeSemJudg ContextLaws.
Import ListNotations.

(** * Symmetry and transitivity at a stage *)

(** A base related at a point stays related under a shift of the
    stage. *)
Lemma cper_base_shift A rho delta r s c c' : cereg rho ->
  cper A rho (dscons (dsubst delta r) delta) c c' ->
  cper A (cenv_shift s rho) (dscons (dsubst (dcomp s delta) r) (dcomp s delta))
    (comp_shift s c) (comp_shift s c').
Proof.
  intros G P; apply (proj1 (cper_ext_iff _ _ _ _ _ _ _ (cereg_shift _ _ G) (cereg_shift _ _ G)
    (ceenv_refl _) (seq_shift_cons s delta r))), cper_shift; assumption.
Qed.

Lemma ckan_at_sym A A' rho rho' delta : cereg rho -> cereg rho' ->
  ckan_at A A' rho rho' delta -> ckan_at A' A rho' rho delta.
Proof.
  intros G G' K r r1 r' r1' a a' t t' b b' Er Er' Ea HL Hb Ht Htb.
  assert (HL0 : forall x, cteq A' rho' (dscons x delta) A rho (dscons x delta))
    by (intros x; exact (cteq_line_dvar _ _ _ _ _ _ G' G (HL dvar x))).
  destruct (K r1 r r1' r' a' a t' t b' b) as (C1 & C2 & C3).
  - symmetry; exact Er.
  - symmetry; exact Er'.
  - intros sigma; symmetry; exact (Ea sigma).
  - intros sigma x; exact (cteq_sym _ _ _ _ _ _ (HL sigma x)).
  - rewrite <- Er; apply (proj1 (cper_teq _ _ _ _ _ _ _ _ (HL0 _))).
    exact (cper_sym _ _ _ _ _ _ _ _ (HL0 _) Hb).
  - intros sigma x Ha'; apply (proj2 (Ea sigma)) in Ha'.
    apply (proj1 (cper_teq _ _ _ _ _ _ _ _ (HL sigma x))).
    exact (cper_sym _ _ _ _ _ _ _ _ (HL sigma x) (Ht sigma x Ha')).
  - intros sigma Ha'; apply (proj2 (Ea sigma)) in Ha'.
    assert (Es : dsubst (dcomp sigma delta) r = dsubst (dcomp sigma delta) r1)
      by (rewrite !dsubst_dcomp, Er; reflexivity).
    rewrite <- Es; apply (proj1 (cper_teq _ _ _ _ _ _ _ _ (HL sigma _))).
    refine (cper_trans _ _ _ _ _ _ _ _ _ (HL sigma _)
      (cper_sym _ _ _ _ _ _ _ _ (HL sigma _) (Ht sigma _ Ha')) _).
    refine (cper_trans _ _ _ _ _ _ _ _ _ (HL sigma _) (Htb sigma Ha') _).
    exact (cper_base_shift _ _ _ _ _ _ _ G' Hb).
  - rewrite <- Er' in C1, C2, C3.
    pose proof (HL0 (dsubst delta r')) as H0.
    assert (P1 : cper A' rho' (dscons (dsubst delta r') delta) (ceval (com A' r r' a t b) rho' delta)
      (ceval (com A r1 r1' a' t' b') rho delta))
      by exact (cper_sym _ _ _ _ _ _ _ _ H0 (proj2 (cper_teq _ _ _ _ _ _ _ _ H0) C1)).
    assert (Sa : forall c, sat delta c <-> sat (dcomp dvar delta) c)
      by (intros c; symmetry; apply Semantics.sat_ext, dcomp_id_l).
    split; [exact P1 | split].
    + intros Ha; refine (cper_trans _ _ _ _ _ _ _ _ _ H0 P1 _).
      refine (cper_trans _ _ _ _ _ _ _ _ _ H0 (proj2 (cper_teq _ _ _ _ _ _ _ _ H0)
        (C2 (proj2 (Sa _) (proj1 (Ea dvar) (proj1 (Sa _) Ha))))) _).
      exact (cper_line_dvar _ _ _ _ _ _ _ G' G (Ht dvar _ (proj1 (Sa _) Ha))).
    + intros Hr; refine (cper_trans _ _ _ _ _ _ _ _ _ H0 P1 _).
      refine (cper_trans _ _ _ _ _ _ _ _ _ H0 (proj2 (cper_teq _ _ _ _ _ _ _ _ H0)
        (C3 (eq_trans (eq_sym Er) Hr))) _).
      rewrite <- Hr; exact Hb.
Qed.

(** Transitivity takes the middle line at the right side's
    environment, related to itself, and its equality with the left
    line along the line. *)
Lemma ckan_at_trans A A' A'' rho rho' delta : cereg rho -> cereg rho' ->
  (forall sigma x, cteq A (cenv_shift sigma rho) (dscons x (dcomp sigma delta))
     A' (cenv_shift sigma rho') (dscons x (dcomp sigma delta))) ->
  ckan_at A A' rho rho' delta -> ckan_at A' A'' rho' rho' delta -> ckan_at A A'' rho rho' delta.
Proof.
  intros G G' HA K1 K2 r r1 r' r1' a a' t t' b b' Er Er' Ea HL Hb Ht Htb.
  assert (H0 : forall x, cteq A rho (dscons x delta) A' rho' (dscons x delta))
    by (intros x; exact (cteq_line_dvar _ _ _ _ _ _ G G' (HA dvar x))).
  destruct (K1 r r1 r' r1' a a' t t' b b' Er Er' Ea HA Hb Ht Htb) as (C1 & C2 & C3).
  split; [| exact (conj C2 C3)].
  destruct (K2 r1 r1 r1' r1' a' a' t' t' b' b') as (D1 & _); try reflexivity.
  - intros sigma x; exact (cteq_trans _ _ _ _ _ _ _ _ _ (cteq_sym _ _ _ _ _ _ (HA sigma x)) (HL sigma x)).
  - rewrite <- Er; apply (proj1 (cper_teq _ _ _ _ _ _ _ _ (H0 _))).
    exact (cper_trans _ _ _ _ _ _ _ _ _ (H0 _) (cper_sym _ _ _ _ _ _ _ _ (H0 _) Hb) Hb).
  - intros sigma x Ha'; apply (proj2 (Ea sigma)) in Ha'.
    apply (proj1 (cper_teq _ _ _ _ _ _ _ _ (HA sigma x))).
    exact (cper_trans _ _ _ _ _ _ _ _ _ (HA sigma x)
      (cper_sym _ _ _ _ _ _ _ _ (HA sigma x) (Ht sigma x Ha')) (Ht sigma x Ha')).
  - intros sigma Ha'; apply (proj2 (Ea sigma)) in Ha'.
    assert (Es : dsubst (dcomp sigma delta) r = dsubst (dcomp sigma delta) r1)
      by (rewrite !dsubst_dcomp, Er; reflexivity).
    rewrite <- Es; apply (proj1 (cper_teq _ _ _ _ _ _ _ _ (HA sigma _))).
    refine (cper_trans _ _ _ _ _ _ _ _ _ (HA sigma _)
      (cper_sym _ _ _ _ _ _ _ _ (HA sigma _) (Ht sigma _ Ha')) _).
    refine (cper_trans _ _ _ _ _ _ _ _ _ (HA sigma _) (Htb sigma Ha') _).
    exact (cper_base_shift _ _ _ _ _ _ _ G Hb).
  - rewrite <- Er' in D1.
    exact (cper_trans _ _ _ _ _ _ _ _ _ (H0 _) C1 (proj2 (cper_teq _ _ _ _ _ _ _ _ (H0 _)) D1)).
Qed.

(** * Symmetry and transitivity along lines *)

Lemma ckan_line_sym phi Gamma A A' : csem_ctx phi Gamma -> ckan_line phi Gamma A A' ->
  ckan_line phi Gamma A' A.
Proof.
  intros HG K delta tau rho tau' rho' G G' Hphi Hs.
  apply ckan_at_sym; [exact G' | exact G |].
  apply K; [exact G' | exact G | exact Hphi |].
  intros sigma x; apply csub_per_sym; [exact (HG _ (Hphi sigma x)) | exact (cereg_shift _ _ G) |
    exact (cereg_shift _ _ G') | exact (Hs sigma x)].
Qed.

Lemma ckan_line_trans phi Gamma A A' A'' : csem_ty_eq phi Gamma A A' -> ckan_line phi Gamma A A' ->
  ckan_line phi Gamma A' A'' -> ckan_line phi Gamma A A''.
Proof.
  intros (HG & HA) K1 K2 delta tau rho tau' rho' G G' Hphi Hs.
  apply (ckan_at_trans _ (ty_subst tau' A')); [exact G | exact G' | | exact (K1 _ _ _ _ _ G G' Hphi Hs) |].
  - intros sigma x; exact (HA _ _ _ _ _ (Hphi sigma x) (cereg_shift _ _ G) (cereg_shift _ _ G') (Hs sigma x)).
  - apply K2; [exact G' | exact G' | exact Hphi |].
    intros sigma x; exact (csub_per_refl_r _ _ _ _ _ _ (HG _ (Hphi sigma x)) (cereg_shift _ _ G)
      (cereg_shift _ _ G') (Hs sigma x)).
Qed.

(** * Splits and absurd hypotheses *)

(** A split that holds along a line holds at its generic point, so one
    of its sides holds along the whole line. *)
Lemma line_split phi a b delta : entails phi (cor a b) ->
  (forall sigma x, Instances.sat (dscons x (dcomp sigma delta)) phi) ->
  (forall sigma x, Instances.sat (dscons x (dcomp sigma delta)) (a :: phi)) \/
  (forall sigma x, Instances.sat (dscons x (dcomp sigma delta)) (b :: phi)).
Proof.
  intros Hab Hs.
  assert (L : forall c, entails [] (csubst (dscons (dvar 0) (dcomp dshift delta)) c) ->
    forall sigma x, Instances.sat (dscons x (dcomp sigma delta)) (c :: phi)).
  { intros c Hc sigma x; apply Instances.sat_cons; [exact (Hs sigma x) |].
    apply decide_sound, decide_call_at; rewrite decide_call_generic; exact (decide_complete _ _ Hc). }
  destruct (entails_nil_or _ _ (Instances.sat_entails _ _ _ (Hs dshift (dvar 0)) Hab)) as [Ha | Hb];
    [left | right]; apply L; assumption.
Qed.

Lemma ckan_line_split phi Gamma A A' a b : entails phi (cor a b) ->
  ckan_line (a :: phi) Gamma A A' -> ckan_line (b :: phi) Gamma A A' -> ckan_line phi Gamma A A'.
Proof.
  intros Hab Ka Kb delta tau rho tau' rho' G G' Hs Hsub.
  destruct (line_split _ _ _ _ Hab Hs) as [H | H]; [apply Ka | apply Kb]; assumption.
Qed.

Lemma ckan_line_absurd phi Gamma A A' : entails phi cbot -> ckan_line phi Gamma A A'.
Proof. intros H delta tau rho tau' rho' _ _ Hs _; exfalso; exact (sat_absurd _ _ (Hs dvar (dvar 0)) H). Qed.

(** Stronger hypotheses keep the predicate. *)
Lemma ckan_line_le psi phi Gamma A A' : cof_le psi phi -> ckan_line phi Gamma A A' ->
  ckan_line psi Gamma A A'.
Proof.
  intros L K delta tau rho tau' rho' G G' Hs; apply K; [exact G | exact G' |].
  intros sigma x; exact (sat_cof_le _ _ _ L (Hs sigma x)).
Qed.

(** * At every substitution of dimensions *)

Definition ckanv (phi : list cof) (Gamma : list ty) (A A' : ty) : Prop :=
  forall zeta, ckan_line (map (csubst zeta) phi) (dctx zeta Gamma) (ty_dsubst zeta A) (ty_dsubst zeta A').

Lemma ckanv_ckv phi Gamma A A' : ckv phi Gamma A A' -> ckanv phi Gamma A A'.
Proof. intros K zeta; exact (ckan_line_ckv _ _ _ _ (ckv_dsubst _ _ _ _ _ K)). Qed.

Lemma ckanv_sym phi Gamma A A' : csv phi Gamma A A' -> ckanv phi Gamma A A' -> ckanv phi Gamma A' A.
Proof. intros H K zeta; exact (ckan_line_sym _ _ _ _ (proj1 (H zeta)) (K zeta)). Qed.

Lemma ckanv_trans phi Gamma A A' A'' : csv phi Gamma A A' -> ckanv phi Gamma A A' ->
  ckanv phi Gamma A' A'' -> ckanv phi Gamma A A''.
Proof. intros H K K' zeta; exact (ckan_line_trans _ _ _ _ _ (H zeta) (K zeta) (K' zeta)). Qed.

Lemma ckanv_split phi Gamma A A' a b : entails phi (cor a b) ->
  ckanv (a :: phi) Gamma A A' -> ckanv (b :: phi) Gamma A A' -> ckanv phi Gamma A A'.
Proof.
  intros Hab Ka Kb zeta; exact (ckan_line_split _ _ _ _ _ _ (entails_subst _ _ Hab zeta) (Ka zeta) (Kb zeta)).
Qed.

Lemma ckanv_absurd phi Gamma A A' : entails phi cbot -> ckanv phi Gamma A A'.
Proof. intros H zeta; exact (ckan_line_absurd _ _ _ _ (entails_subst _ _ H zeta)). Qed.

Lemma ckanv_le psi phi Gamma A A' : cof_le psi phi -> ckanv phi Gamma A A' -> ckanv psi Gamma A A'.
Proof. intros L K zeta; exact (ckan_line_le _ _ _ _ _ (cof_le_csubst _ _ zeta L) (K zeta)). Qed.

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
