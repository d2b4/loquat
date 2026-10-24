(** The rule of [s1ind] in C3's completeness model at one stage where
    both scrutinees read [base] from then on: each [s1ind] is related
    to its branch at [base], and the branches are related.

    Source: Written here, after C3's NbeSemIfStage.v, whose case of
    [if] at a constant it restates for [s1ind] at [base], with the rule
    [E_s1ind] of C3's Typing.v, after Sterling and Angiuli, arXiv
    2101.11479v2, Fig. 10 (p. 21).

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianInterval.Instances, CartesianCircle.NbeSemMotive,
    CartesianCircle.NbeNeS1ind, CartesianCircle.NbeSemS1, CartesianCircle.SubstLaws,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianCircle Require Export NbeSemMotive NbeNeS1ind.
From Loquat.CartesianCircle Require Import SubstLaws NbeSemS1.
Import ListNotations.

Section S1ind.

Variables (phi : list cof) (Gamma : list ty) (C C' : ty) (b b' l l' x x' : tm).
Hypotheses (HC : csem_ty_eq phi (TS1 :: Gamma) C C')
  (Hb : csem_tm_eq phi Gamma b b' (ty_subst1 tbase C))
  (Hx : csem_tm_eq phi Gamma x x' TS1).
Variables (delta : stage) (tau tau' : nat -> tm) (rho rho' : cenv).
Hypotheses (Hs : Instances.sat delta phi) (G : cereg rho) (G' : cereg rho')
  (E : csub_per Gamma delta tau rho tau' rho').

Local Notation A := (ty_subst (scons (tm_subst tau x) tau) C).
Local Notation X := (ceval (tm_subst tau x) rho delta).
Local Notation X' := (ceval (tm_subst tau' x') rho' delta).
Local Notation c := (ceval (s1ind (ty_subst (up tau) C) (tm_subst tau b) (tm_subst (dlift tau) l)
                              (tm_subst tau x)) rho delta).
Local Notation c' := (ceval (s1ind (ty_subst (up tau') C') (tm_subst tau' b')
                               (tm_subst (dlift tau') l') (tm_subst tau' x')) rho' delta).

Lemma s1ind_scrut : cper TS1 rho delta X X'.
Proof. exact (proj2 Hx delta tau rho tau' rho' Hs G G' E). Qed.

(** The premises at the stage [σ]. *)
Lemma s1ind_prem_at sigma :
  Instances.sat (dcomp sigma delta) phi /\ cereg (cenv_shift sigma rho) /\
  cereg (cenv_shift sigma rho') /\
  csub_per Gamma (dcomp sigma delta) tau (cenv_shift sigma rho) tau' (cenv_shift sigma rho') /\
  csub_per Gamma (dcomp sigma delta) tau (cenv_shift sigma rho) tau (cenv_shift sigma rho).
Proof.
  pose proof (Instances.sat_comp _ sigma _ Hs) as Hs1.
  pose proof (cereg_shift sigma _ G) as G1. pose proof (cereg_shift sigma _ G') as G1'.
  pose proof (csub_per_shift _ _ _ _ _ _ sigma G G' E) as E1.
  split; [exact Hs1 | split; [exact G1 | split; [exact G1' | split; [exact E1 |]]]].
  exact (csub_per_refl_l _ _ _ _ _ _ (proj1 (proj1 Hx) _ Hs1) G1 G1' E1).
Qed.

(** The scrutinee at the stage [σ], related to itself, and the closure
    of the motive at it. *)
Lemma s1ind_scrut_at sigma :
  cper TS1 (cenv_shift sigma rho) (dcomp sigma delta) (comp_shift sigma X)
    (ceval (tm_subst tau x) (cenv_shift sigma rho) (dcomp sigma delta)) /\
  cteq A (cenv_shift sigma rho) (dcomp sigma delta) A (cenv_shift sigma rho) (dcomp sigma delta).
Proof.
  destruct (s1ind_prem_at sigma) as (Hs1 & G1 & G1' & E1 & E1l).
  pose proof (cper_refl TS1 rho delta TS1 rho delta _ _ I s1ind_scrut) as Hxx.
  pose proof (cper_shift _ _ _ _ _ sigma G Hxx) as H.
  pose proof (comp_eq_eval_shift (tm_subst tau x) rho delta sigma G) as Ex.
  assert (Hy : cper TS1 (cenv_shift sigma rho) (dcomp sigma delta) (comp_shift sigma X)
                 (ceval (tm_subst tau x) (cenv_shift sigma rho) (dcomp sigma delta)))
    by exact (cper_r_eq _ _ _ _ _ _ G1 (creg_eval _ _ _ G1) Ex H).
  split; [exact Hy |].
  apply (csem_motive_scons phi Gamma TS1 C C _ _ _ _ _ _ _ (csem_ty_wf_l _ _ _ _ HC) Hs1 G1 G1 E1l).
  exact (cper_ext _ _ _ _ _ _ _ _ _ G1 G1 (ceenv_refl _) (seq_refl _) Ex Ex
           (creg_eval _ _ _ G1) (creg_eval _ _ _ G1) H).
Qed.

(** [base] at every stage, from some fuel on. *)
Lemma crnf_eval_base rho0 delta0 s : crnf (comp_shift s (ceval tbase rho0 delta0)) tbase.
Proof. exists 1; intros [| m] Hm; [inversion Hm | reflexivity]. Qed.

(** The motive's instance at [base], read by the scrutinee from the
    stage [σ] on, is its instance at the scrutinee. *)
Lemma s1ind_motive_base sigma :
  (forall s, crnf (comp_shift s (comp_shift sigma X)) tbase) ->
  cteq (ty_subst (scons tbase tau) C) (cenv_shift sigma rho) (dcomp sigma delta)
    A (cenv_shift sigma rho) (dcomp sigma delta).
Proof.
  intros Hc.
  destruct (s1ind_prem_at sigma) as (Hs1 & G1 & G1' & E1 & E1l).
  destruct (s1ind_scrut_at sigma) as (Hy & _).
  assert (Rx : creg (comp_shift sigma X)) by (apply creg_shift, creg_eval, G).
  assert (Hb0 : cper TS1 (cenv_shift sigma rho) (dcomp sigma delta)
                  (ceval tbase (cenv_shift sigma rho) (dcomp sigma delta)) (comp_shift sigma X)).
  { apply (cper_s1_nf (cenv_shift sigma rho) (dcomp sigma delta)); [apply creg_eval, G1 | exact Rx |].
    intros s; exists tbase; split; [apply crnf_eval_base | split; [apply Hc | split]];
      intros _ s'; cbn [s1act]; [exists 1; intros [| m] Hm; [inversion Hm | reflexivity] |].
    apply (crnf_comp_eq _ _ _ (comp_eq_sym _ _ (comp_eq_shift_comp s' s _ Rx))), Hc. }
  apply (csem_motive_scons phi Gamma TS1 C C _ _ _ _ _ _ _ (csem_ty_wf_l _ _ _ _ HC) Hs1 G1 G1 E1l).
  exact (cper_trans TS1 _ _ TS1 (cenv_shift sigma rho) (dcomp sigma delta) _ _ _ I Hb0 Hy).
Qed.

(** Where the scrutinee reads [base] from the stage [σ] on, the
    branches at [base] are related there at the motive's instance at
    the scrutinee. *)
Lemma s1ind_base_at sigma : (forall s, crnf (comp_shift s (comp_shift sigma X)) tbase) ->
  cper A (cenv_shift sigma rho) (dcomp sigma delta)
    (comp_shift sigma (ceval (tm_subst tau b) rho delta))
    (comp_shift sigma (ceval (tm_subst tau' b') rho' delta)).
Proof.
  intros Hc.
  destruct (s1ind_prem_at sigma) as (Hs1 & G1 & G1' & E1 & _).
  pose proof (proj2 Hb _ _ _ _ _ Hs1 G1 G1' E1) as Hd.
  rewrite ty_subst_subst1, ty_subst1_up in Hd; cbn [tm_subst] in Hd.
  apply (cper_teq _ _ _ _ _ _ _ _ (s1ind_motive_base sigma Hc)) in Hd.
  refine (cper_ext _ _ _ _ _ _ _ _ _ G1 G1 (ceenv_refl _) (seq_refl _) _ _
            (creg_shift _ _ (creg_eval _ _ _ G)) (creg_shift _ _ (creg_eval _ _ _ G')) Hd);
    apply comp_eq_sym, comp_eq_eval_shift; assumption.
Qed.

(** Where both scrutinees read [base] from the stage [σ] on, each
    [s1ind] is related to its branch at [base], and the branches are
    related. *)
Lemma s1ind_stage_base sigma :
  (forall s, crnf (comp_shift s (comp_shift sigma X)) tbase) ->
  (forall s, crnf (comp_shift s (comp_shift sigma X')) tbase) ->
  cper A (cenv_shift sigma rho) (dcomp sigma delta) (comp_shift sigma c) (comp_shift sigma c').
Proof.
  intros Hc Hc'.
  destruct (s1ind_prem_at sigma) as (_ & G1 & _).
  destruct (s1ind_scrut_at sigma) as (_ & TA).
  pose proof (s1ind_base_at sigma Hc) as Hd1.
  pose proof (cper_s1ind_shift_base _ _ _ (ty_subst (up tau) C) _ (tm_subst (dlift tau) l) _ _ _
    sigma G1 TA G Hc (cper_refl _ _ _ _ _ _ _ _ TA Hd1)) as L.
  pose proof (cper_s1ind_shift_base _ _ _ (ty_subst (up tau') C') _ (tm_subst (dlift tau') l') _ _ _
    sigma G1 TA G' Hc' (cper_refl _ _ _ _ _ _ _ _ TA (cper_sym _ _ _ _ _ _ _ _ TA Hd1))) as R.
  exact (cper_trans _ _ _ _ _ _ _ _ _ TA L
           (cper_trans _ _ _ _ _ _ _ _ _ TA Hd1 (cper_sym _ _ _ _ _ _ _ _ TA R))).
Qed.

End S1ind.
