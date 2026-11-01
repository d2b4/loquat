(** The semantic rules of C4's completeness model for [bool] and its
    constants, for the formation and congruence of [Π] and [Σ] types,
    for context conversion, and for judgments under absurd or split
    cofibration hypotheses (C4's Norm, part (n3d8d1),
    docs/plans/c4-norm.md; NbeSemJudg.v states the judgments). Related
    substitutions stay related at a shifted stage and under a renaming
    of their environments, where the hypotheses still hold.

    Source: Written here, following C3's NbeSemForm.v (CartesianCircle),
    its rules named above. Departures: C3's relations at [Π] and [Σ]
    are clauses of [cteq]; C4's are the constructors [teq_pi] and
    [teq_sigma] of NbePer.v, whose relations at the parts are indices,
    here the relations at the parts' left closures ([cteq_cper] of
    NbePerLeft.v), at the larger of the levels of the parts;
    [teq_sigma] also asks the family to relate neutrals reflected at
    it ([creflect_rel_lvl]). The contexts' rules are in NbeSemJudg.v.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianInterval.Entailment, CartesianInterval.Instances,
    CartesianInterval.InstanceLaws, CartesianUniverses.NbeSemJudg,
    CartesianUniverses.NbePerLeft, CartesianUniverses.NbePerLevels, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith.
From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianInterval Require Import Entailment InstanceLaws.
From Loquat.CartesianUniverses Require Import NbePerLevels NbePerLeft.
From Loquat.CartesianUniverses Require Export NbeSemJudg.
Import ListNotations.

(** * Related substitutions at a shifted stage and under a renaming *)

(** The premises of a judgment hold again at a shifted stage, under a
    renaming of the environments. *)
Lemma csem_kripke phi Gamma delta tau rho tau' rho' xi sigma : csem_ctx phi Gamma ->
  Instances.sat delta phi -> cereg rho -> cereg rho' -> csub_per Gamma delta tau rho tau' rho' ->
  Instances.sat (dcomp sigma delta) phi /\
  cereg (cenv_ren xi (cenv_shift sigma rho)) /\ cereg (cenv_ren xi (cenv_shift sigma rho')) /\
  csub_per Gamma (dcomp sigma delta) tau (cenv_ren xi (cenv_shift sigma rho))
    tau' (cenv_ren xi (cenv_shift sigma rho')).
Proof.
  intros HG Hs G G' E.
  assert (Hs' : Instances.sat (dcomp sigma delta) phi) by exact (Instances.sat_comp _ sigma _ Hs).
  split; [exact Hs' |].
  split; [apply cereg_ren, cereg_shift, G |]. split; [apply cereg_ren, cereg_shift, G' |].
  apply csub_per_kripke; [exact G | exact G' | exact (csem_ctx_csctx _ _ _ HG Hs') | exact E].
Qed.

(** * Booleans *)

Lemma csem_bool phi Gamma : csem_ctx phi Gamma -> csem_wf_ty phi Gamma TBool.
Proof.
  intros HG; split; [exact HG |]; exists 0; intros.
  exists bool_rel; apply teq_bool, releq_refl.
Qed.

Lemma cper_const t rho rho' delta : t = ttrue \/ t = tfalse -> cereg rho -> cereg rho' ->
  cper TBool rho delta (ceval t rho delta) (ceval t rho' delta).
Proof.
  intros Ht G G'; exists 0, bool_rel; split; [apply teq_bool, releq_refl |].
  split; [apply creg_eval, G | split; [apply creg_eval, G' |]].
  assert (N : forall rho0 sigma, cnf (ceval t rho0 delta) sigma t)
    by (intros rho0 sigma; exists 1; intros [| m] Hm; try (inversion Hm; fail);
        destruct Ht as [-> | ->]; reflexivity).
  assert (S : forall rho0, cboolean (ceval t rho0 delta)).
  { intros rho0; split.
    - intros [| m] sigma; [left; reflexivity | right; exists t].
      destruct Ht as [-> | ->]; reflexivity.
    - intros sigma s t' _ H; rewrite <- (cnf_unique _ _ _ _ (N rho0 sigma) H); apply N. }
  split; [apply S | split; [apply S |]].
  intros sigma; exists t; split; apply N.
Qed.

Lemma csem_true phi Gamma : csem_ctx phi Gamma -> csem_has_ty phi Gamma ttrue TBool.
Proof.
  intros HG; split; [apply csem_bool, HG |].
  intros delta tau rho tau' rho' _ G G' _; apply cper_const; [left; reflexivity | exact G | exact G'].
Qed.

Lemma csem_false phi Gamma : csem_ctx phi Gamma -> csem_has_ty phi Gamma tfalse TBool.
Proof.
  intros HG; split; [apply csem_bool, HG |].
  intros delta tau rho tau' rho' _ G G' _; apply cper_const; [right; reflexivity | exact G | exact G'].
Qed.

(** * [Π] and [Σ] types *)

(** The family, substituted by the lifted substitutions and read under
    the environments extended by related arguments at a shifted stage
    and under a renaming, at the family's level. *)
Lemma csem_family phi Gamma A B B' l delta tau rho tau' rho' xi sigma a a' : csem_ctx phi Gamma ->
  (forall delta tau rho tau' rho', Instances.sat delta phi -> cereg rho -> cereg rho' ->
     csub_per (A :: Gamma) delta tau rho tau' rho' ->
     cteq l (ty_subst tau B) rho delta (ty_subst tau' B') rho' delta) ->
  Instances.sat delta phi -> cereg rho -> cereg rho' -> csub_per Gamma delta tau rho tau' rho' ->
  cper (ty_subst tau A) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) a a' ->
  cteq l (ty_subst (up tau) B) (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)
    (ty_subst (up tau') B') (ccons a' (cenv_ren xi (cenv_shift sigma rho'))) (dcomp sigma delta).
Proof.
  intros HG HB Hs G G' E Ha.
  destruct (csem_kripke _ _ _ _ _ _ _ xi sigma HG Hs G G' E) as (Hs' & G1 & G1' & E1).
  destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
  apply HB; [exact Hs' | apply cereg_ccons; assumption | apply cereg_ccons; assumption |].
  exact (csub_per_up _ _ _ _ _ _ _ _ _ G1 G1' E1 Ha).
Qed.

Lemma csem_ty_lvl_pi phi Gamma A A' B B' lA lB : csem_ctx phi Gamma ->
  csem_ty_lvl phi Gamma lA A A' -> csem_ty_lvl phi (A :: Gamma) lB B B' ->
  csem_ty_lvl phi Gamma (max lA lB) (TPi A B) (TPi A' B').
Proof.
  intros HG HA HB delta tau rho tau' rho' Hs G G' E; cbn [ty_subst].
  eexists; eapply teq_pi with
    (RA := fun xi sigma => cper (ty_subst tau A) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta))
    (RB := fun xi sigma a a' =>
             cper (ty_subst (up tau) B) (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)).
  - intros xi sigma.
    destruct (csem_kripke _ _ _ _ _ _ _ xi sigma HG Hs G G' E) as (Hs' & G1 & G1' & E1).
    exact (cteq_cper_le _ _ _ _ _ _ _ _ (Nat.le_max_l _ _) G1 G1' (HA _ _ _ _ _ Hs' G1 G1' E1)).
  - intros xi sigma a a' Ha; destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
    apply (cteq_cper_le lB); [apply Nat.le_max_r | apply cereg_ccons, cereg_ren, cereg_shift; assumption
      | apply cereg_ccons, cereg_ren, cereg_shift; assumption |].
    exact (csem_family _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HG HB Hs G G' E Ha).
  - apply releq_refl.
Qed.

Corollary csem_ty_pi phi Gamma A A' B B' :
  csem_ty_eq phi Gamma A A' -> csem_ty_eq phi (A :: Gamma) B B' ->
  csem_ty_eq phi Gamma (TPi A B) (TPi A' B').
Proof.
  intros (HG & lA & HA) (_ & lB & HB); split; [exact HG |].
  exists (max lA lB); exact (csem_ty_lvl_pi _ _ _ _ _ _ _ _ HG HA HB).
Qed.

Lemma csem_ty_lvl_sigma phi Gamma A A' B B' lA lB : csem_ctx phi Gamma ->
  csem_ty_lvl phi Gamma lA A A' -> csem_ty_lvl phi (A :: Gamma) lB B B' ->
  csem_ty_lvl phi Gamma (max lA lB) (TSigma A B) (TSigma A' B').
Proof.
  intros HG HA HB delta tau rho tau' rho' Hs G G' E; cbn [ty_subst].
  assert (DB : forall xi sigma a a',
    cper (ty_subst tau A) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) a a' ->
    teq (max lA lB) (ty_subst (up tau) B) (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)
      (ty_subst (up tau') B') (ccons a' (cenv_ren xi (cenv_shift sigma rho'))) (dcomp sigma delta)
      (cper (ty_subst (up tau) B) (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta))).
  { intros xi sigma a a' Ha; destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
    apply (cteq_cper_le lB); [apply Nat.le_max_r | apply cereg_ccons, cereg_ren, cereg_shift; assumption
      | apply cereg_ccons, cereg_ren, cereg_shift; assumption |].
    exact (csem_family _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HG HB Hs G G' E Ha). }
  eexists; eapply teq_sigma with
    (RA0 := cper (ty_subst tau A) rho delta)
    (RB0 := fun a a' => cper (ty_subst (up tau) B) (ccons a rho) delta)
    (RA := fun xi sigma => cper (ty_subst tau A) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta))
    (RB := fun xi sigma a a' =>
             cper (ty_subst (up tau) B) (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)).
  - exact (cteq_cper_le _ _ _ _ _ _ _ _ (Nat.le_max_l _ _) G G' (HA _ _ _ _ _ Hs G G' E)).
  - intros a a' Ha; destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
    apply (cteq_cper_le lB); [apply Nat.le_max_r | apply cereg_ccons; assumption
      | apply cereg_ccons; assumption |].
    apply HB; [exact Hs | apply cereg_ccons; assumption | apply cereg_ccons; assumption |].
    exact (csub_per_up _ _ _ _ _ _ _ _ _ G G' E Ha).
  - intros xi sigma.
    destruct (csem_kripke _ _ _ _ _ _ _ xi sigma HG Hs G G' E) as (Hs' & G1 & G1' & E1).
    exact (cteq_cper_le _ _ _ _ _ _ _ _ (Nat.le_max_l _ _) G1 G1' (HA _ _ _ _ _ Hs' G1 G1' E1)).
  - exact DB.
  - intros xi sigma a a' Ha e' He; destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
    apply (creflect_rel_lvl _ _ _ _ _ _ _ _ _ (cereg_ccons _ _ Ra (cereg_ren _ _ (cereg_shift _ _ G)))
      (cereg_ccons _ _ Ra' (cereg_ren _ _ (cereg_shift _ _ G'))) He (DB _ _ _ _ Ha)).
  - apply releq_refl.
Qed.

Corollary csem_ty_sigma phi Gamma A A' B B' :
  csem_ty_eq phi Gamma A A' -> csem_ty_eq phi (A :: Gamma) B B' ->
  csem_ty_eq phi Gamma (TSigma A B) (TSigma A' B').
Proof.
  intros (HG & lA & HA) (_ & lB & HB); split; [exact HG |].
  exists (max lA lB); exact (csem_ty_lvl_sigma _ _ _ _ _ _ _ _ HG HA HB).
Qed.

(** * Context conversion *)

(** Types equal in [Γ] extended by [A] are equal in [Γ] extended by a
    type equal to [A]. *)
Lemma csem_ty_ctx_conv phi Gamma A A' B B' :
  csem_ty_eq phi Gamma A A' -> csem_ty_eq phi (A :: Gamma) B B' ->
  csem_ty_eq phi (A' :: Gamma) B B'.
Proof.
  intros HA (_ & lB & HB); pose proof (csem_ty_wf_r _ _ _ _ HA) as (HG & HA').
  destruct HA as (_ & lA & HA).
  split; [split; [exact HG | exact HA'] |].
  exists lB; intros delta tau rho tau' rho' Hs G G' (E1 & E2).
  apply HB; [exact Hs | exact G | exact G' | split; [exact E1 |]].
  refine (proj2 (cper_teq _ _ _ _ _ _ _ _ _ G G (HA _ _ _ _ _ Hs G G _)) E2).
  exact (csub_per_refl_l _ _ _ _ _ _ (csem_ctx_csctx _ _ _ HG Hs) G G' E1).
Qed.

(** * Absurd and split hypotheses *)

Lemma csem_ty_absurd phi Gamma A B :
  csem_ctx phi Gamma -> entails phi cbot -> csem_ty_eq phi Gamma A B.
Proof.
  intros HG Hb; split; [exact HG |].
  exists 0; intros delta tau rho tau' rho' Hs; exfalso; exact (sat_absurd _ _ Hs Hb).
Qed.

Lemma csem_tm_absurd phi Gamma t u A :
  csem_ctx phi Gamma -> entails phi cbot -> csem_tm_eq phi Gamma t u A.
Proof.
  intros HG Hb; split; [apply csem_ty_absurd; assumption |].
  intros delta tau rho tau' rho' Hs; exfalso; exact (sat_absurd _ _ Hs Hb).
Qed.

(** Under a split, each side chose its level; the larger serves
    both. *)
Lemma csem_ty_split phi Gamma A B a b :
  csem_ctx phi Gamma -> entails phi (cor a b) ->
  csem_ty_eq (a :: phi) Gamma A B -> csem_ty_eq (b :: phi) Gamma A B ->
  csem_ty_eq phi Gamma A B.
Proof.
  intros HG Hab (_ & la & Ha) (_ & lb & Hb); split; [exact HG |].
  exists (max la lb); intros delta tau rho tau' rho' Hs G G' E.
  destruct (split_stage _ _ _ _ Hs Hab) as [[_ H] | [_ H]].
  - exact (cteq_cumu _ _ _ _ _ _ _ _ (Nat.le_max_l _ _) (Ha _ _ _ _ _ H G G' E)).
  - exact (cteq_cumu _ _ _ _ _ _ _ _ (Nat.le_max_r _ _) (Hb _ _ _ _ _ H G G' E)).
Qed.

Lemma csem_tm_split phi Gamma t u A a b :
  csem_ctx phi Gamma -> entails phi (cor a b) ->
  csem_tm_eq (a :: phi) Gamma t u A -> csem_tm_eq (b :: phi) Gamma t u A ->
  csem_tm_eq phi Gamma t u A.
Proof.
  intros HG Hab (Wa & Ha) (Wb & Hb); split; [exact (csem_ty_split _ _ _ _ _ _ HG Hab Wa Wb) |].
  intros delta tau rho tau' rho' Hs; destruct (split_stage _ _ _ _ Hs Hab) as [[_ H] | [_ H]];
    [apply Ha, H | apply Hb, H].
Qed.

(** * Examples *)

(** [bool → bool] is a type in the empty context. *)
Example csem_wf_pi_bool : csem_wf_ty [] [] (TPi TBool TBool).
Proof.
  apply csem_ty_pi; [apply csem_bool, csem_ctx_nil |].
  apply csem_bool, csem_ctx_cons; [apply csem_ctx_nil | apply csem_bool, csem_ctx_nil].
Qed.
