(** The semantic rules of C2's completeness model for contexts, for
    [bool] and its constants, for the formation and congruence of [Π]
    and [Σ] types, for context conversion, and for judgments under
    absurd or split cofibration hypotheses (NbeSemJudg.v states the
    judgments). Related substitutions stay related at a shifted stage
    and under a renaming of their environments, where the hypotheses
    still hold.

    Source: Written here, following C1c's NbeSemForm.v
    (CartesianPiSigma), unchanged but for its imports, since C2's
    completeness model keeps C1c's laws, with Glue cases, under the
    names its proofs use. C1c's file follows Abel, Normalization by
    Evaluation: Dependent Types and Impredicativity, habilitation
    thesis, LMU München, §4.4 (p. 46): valid contexts, and the semantic
    judgments over related environments, whose rules for function types
    read the family under the environment extended by related arguments,
    here the family substituted by the lifted substitution (NbeSubst.v).
    Departures: C1c's relations at [Π] and [Σ] are Kripke in the stage
    and in renamings, so the rules read the judgments of the components
    at every shifted and renamed environment; and a stage that satisfies
    the hypotheses satisfies one side of an entailed disjunction, and
    none satisfies [0 = 1] (C1a's InstanceLaws.v).

    System: CartesianGlue. Layer: algorithms.
    Dependencies: CartesianInterval.Entailment, CartesianInterval.Instances,
    CartesianInterval.InstanceLaws, CartesianGlue.NbeSemJudg, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianInterval Require Import Entailment InstanceLaws.
From Loquat.CartesianGlue Require Export NbeSemJudg.
Import ListNotations.

(** * Related substitutions at a shifted stage and under a renaming *)

(** The premises of a judgment hold again at a shifted stage, under a
    renaming of the environments. *)
Lemma csem_kripke phi Gamma delta tau rho tau' rho' xi sigma :
  Instances.sat delta phi -> cereg rho -> cereg rho' -> csub_per Gamma delta tau rho tau' rho' ->
  Instances.sat (dcomp sigma delta) phi /\
  cereg (cenv_ren xi (cenv_shift sigma rho)) /\ cereg (cenv_ren xi (cenv_shift sigma rho')) /\
  csub_per Gamma (dcomp sigma delta) tau (cenv_ren xi (cenv_shift sigma rho))
    tau' (cenv_ren xi (cenv_shift sigma rho')).
Proof.
  intros Hs G G' E.
  split; [exact (Instances.sat_comp _ sigma _ Hs) |].
  split; [apply cereg_ren, cereg_shift, G |]. split; [apply cereg_ren, cereg_shift, G' |].
  apply csub_per_kripke; assumption.
Qed.

(** * Contexts *)

Lemma csem_ctx_nil phi : csem_ctx phi [].
Proof. intros delta _; exact I. Qed.

Lemma csem_ctx_cons phi Gamma A :
  csem_ctx phi Gamma -> csem_wf_ty phi Gamma A -> csem_ctx phi (A :: Gamma).
Proof.
  intros HG (_ & HA) delta Hs; split; [apply HG, Hs |].
  intros rho rho' G G' E; apply HA; assumption.
Qed.

(** * Booleans *)

Lemma csem_bool phi Gamma : csem_ctx phi Gamma -> csem_wf_ty phi Gamma TBool.
Proof. intros HG; split; [exact HG | intros; exact I]. Qed.

Lemma cper_const t rho rho' delta : t = ttrue \/ t = tfalse -> cereg rho -> cereg rho' ->
  cper TBool rho delta (ceval t rho delta) (ceval t rho' delta).
Proof.
  intros Ht G G'; split; [apply creg_eval, G | split; [apply creg_eval, G' |]].
  assert (N : forall rho0 sigma, cnf (ceval t rho0 delta) sigma t)
    by (intros rho0 sigma; exists 1; intros [| m] Hm; try (inversion Hm; fail);
        destruct Ht as [-> | ->]; reflexivity).
  assert (S : forall rho0, cbool (ceval t rho0 delta)).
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
    and under a renaming. *)
Lemma csem_family phi Gamma A B B' delta tau rho tau' rho' xi sigma a a' :
  csem_ty_eq phi (A :: Gamma) B B' ->
  Instances.sat delta phi -> cereg rho -> cereg rho' -> csub_per Gamma delta tau rho tau' rho' ->
  cper (ty_subst tau A) (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) a a' ->
  cteq (ty_subst (up tau) B) (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)
    (ty_subst (up tau') B') (ccons a' (cenv_ren xi (cenv_shift sigma rho'))) (dcomp sigma delta).
Proof.
  intros (_ & HB) Hs G G' E Ha.
  destruct (csem_kripke _ _ _ _ _ _ _ xi sigma Hs G G' E) as (Hs' & G1 & G1' & E1).
  destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
  apply HB; [exact Hs' | apply cereg_ccons; assumption | apply cereg_ccons; assumption |].
  exact (csub_per_up _ _ _ _ _ _ _ _ _ G1 G1' E1 Ha).
Qed.

Lemma csem_ty_pi phi Gamma A A' B B' :
  csem_ty_eq phi Gamma A A' -> csem_ty_eq phi (A :: Gamma) B B' ->
  csem_ty_eq phi Gamma (TPi A B) (TPi A' B').
Proof.
  intros (HG & HA) HB; split; [exact HG |]; intros delta tau rho tau' rho' Hs G G' E; split.
  - intros xi sigma.
    destruct (csem_kripke _ _ _ _ _ _ _ xi sigma Hs G G' E) as (Hs' & G1 & G1' & E1).
    apply HA; assumption.
  - intros xi sigma a a' Ha; exact (csem_family _ _ _ _ _ _ _ _ _ _ _ _ _ _ HB Hs G G' E Ha).
Qed.

Lemma csem_ty_sigma phi Gamma A A' B B' :
  csem_ty_eq phi Gamma A A' -> csem_ty_eq phi (A :: Gamma) B B' ->
  csem_ty_eq phi Gamma (TSigma A B) (TSigma A' B').
Proof.
  intros (HG & HA) HB; split; [exact HG |]; intros delta tau rho tau' rho' Hs G G' E.
  split; [apply HA; assumption |].
  split.
  { intros a a' Ha; destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
    apply (proj2 HB); [exact Hs | apply cereg_ccons; assumption | apply cereg_ccons; assumption |].
    exact (csub_per_up _ _ _ _ _ _ _ _ _ G G' E Ha). }
  split.
  - intros xi sigma.
    destruct (csem_kripke _ _ _ _ _ _ _ xi sigma Hs G G' E) as (Hs' & G1 & G1' & E1).
    apply HA; assumption.
  - intros xi sigma a a' Ha; exact (csem_family _ _ _ _ _ _ _ _ _ _ _ _ _ _ HB Hs G G' E Ha).
Qed.

(** * Context conversion *)

(** Types equal in [Γ] extended by [A] are equal in [Γ] extended by a
    type equal to [A]. *)
Lemma csem_ty_ctx_conv phi Gamma A A' B B' :
  csem_ty_eq phi Gamma A A' -> csem_ty_eq phi (A :: Gamma) B B' ->
  csem_ty_eq phi (A' :: Gamma) B B'.
Proof.
  intros HA (_ & HB); pose proof (csem_ty_wf_r _ _ _ _ HA) as (HG & HA').
  split; [intros delta Hs; split; [exact (HG _ Hs) | intros; apply HA'; assumption] |].
  intros delta tau rho tau' rho' Hs G G' (E1 & E2).
  apply HB; [exact Hs | exact G | exact G' | split; [exact E1 |]].
  refine (proj2 (cper_teq _ _ _ _ _ _ _ _ (proj2 HA _ _ _ _ _ Hs G G _)) E2).
  exact (csub_per_refl_l _ _ _ _ _ _ (HG _ Hs) G G' E1).
Qed.

(** * Absurd and split hypotheses *)

Lemma csem_ty_absurd phi Gamma A B :
  csem_ctx phi Gamma -> entails phi cbot -> csem_ty_eq phi Gamma A B.
Proof.
  intros HG Hb; split; [exact HG |].
  intros delta tau rho tau' rho' Hs; exfalso; exact (sat_absurd _ _ Hs Hb).
Qed.

Lemma csem_tm_absurd phi Gamma t u A :
  csem_ctx phi Gamma -> entails phi cbot -> csem_tm_eq phi Gamma t u A.
Proof.
  intros HG Hb; split; [apply csem_ty_absurd; assumption |].
  intros delta tau rho tau' rho' Hs; exfalso; exact (sat_absurd _ _ Hs Hb).
Qed.

Lemma csem_ty_split phi Gamma A B a b :
  csem_ctx phi Gamma -> entails phi (cor a b) ->
  csem_ty_eq (a :: phi) Gamma A B -> csem_ty_eq (b :: phi) Gamma A B ->
  csem_ty_eq phi Gamma A B.
Proof.
  intros HG Hab (_ & Ha) (_ & Hb); split; [exact HG |].
  intros delta tau rho tau' rho' Hs; destruct (split_stage _ _ _ _ Hs Hab) as [[_ H] | [_ H]];
    [apply Ha, H | apply Hb, H].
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
