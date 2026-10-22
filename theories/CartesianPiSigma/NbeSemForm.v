(** The semantic rules of C1c's completeness model for contexts, for
    [bool] and its constants, for the formation and congruence of [Π]
    and [Σ] types, and for judgments under absurd or split cofibration
    hypotheses (NbeSemJudg.v states the judgments). Related
    environments stay related at a shifted stage and under a renaming,
    where the hypotheses still hold.

    Source: Written here, following Abel, Normalization by Evaluation:
    Dependent Types and Impredicativity, habilitation thesis, LMU
    München, §4.4 (p. 46): valid contexts, and the semantic judgments
    over related environments, whose rules for function types read the
    family under the environment extended by related arguments.
    Departures: C1c's relations at [Π] and [Σ] are Kripke in the stage
    and in renamings, so the rules read the judgments of the components
    at every shifted and renamed environment; and a stage that
    satisfies the hypotheses satisfies one side of an entailed
    disjunction (C1a's Decision.v), and none satisfies [0 = 1] (C1a's
    Semantics.v).

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianInterval.Entailment, CartesianInterval.Instances,
    CartesianInterval.Decision, CartesianInterval.Semantics,
    CartesianPiSigma.NbeSemJudg, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances Decision Semantics.
From Loquat.CartesianInterval Require Import Entailment.
From Loquat.CartesianPiSigma Require Export NbeSemJudg.
Import ListNotations.

(** * Related environments at a shifted stage and under a renaming *)

Lemma cenv_per_shift Gamma delta rho rho' tau : cereg rho ->
  cenv_per Gamma delta rho rho' ->
  cenv_per Gamma (dcomp tau delta) (cenv_shift tau rho) (cenv_shift tau rho').
Proof.
  revert rho rho'; induction Gamma as [| A Gamma IH]; intros rho rho' G H; [exact I |].
  destruct H as (H1 & H2); split.
  - exact (IH _ _ (cereg_ctl _ G) H1).
  - exact (cper_shift A _ _ _ _ tau (cereg_ctl _ G) H2).
Qed.

Lemma cenv_per_ren Gamma delta rho rho' xi : cereg rho ->
  cenv_per Gamma delta rho rho' ->
  cenv_per Gamma delta (cenv_ren xi rho) (cenv_ren xi rho').
Proof.
  revert rho rho'; induction Gamma as [| A Gamma IH]; intros rho rho' G H; [exact I |].
  destruct H as (H1 & H2); split.
  - exact (IH _ _ (cereg_ctl _ G) H1).
  - exact (cper_ren A _ _ _ _ xi (cereg_ctl _ G) H2).
Qed.

(** The premises of a judgment hold again at a shifted stage, under a
    renaming. *)
Lemma csem_kripke phi Gamma delta rho rho' xi sigma :
  Instances.sat delta phi -> cereg rho -> cereg rho' -> cenv_per Gamma delta rho rho' ->
  Instances.sat (dcomp sigma delta) phi /\
  cereg (cenv_ren xi (cenv_shift sigma rho)) /\ cereg (cenv_ren xi (cenv_shift sigma rho')) /\
  cenv_per Gamma (dcomp sigma delta) (cenv_ren xi (cenv_shift sigma rho))
    (cenv_ren xi (cenv_shift sigma rho')).
Proof.
  intros Hs G G' E.
  split; [exact (Instances.sat_comp _ sigma _ Hs) |].
  split; [cregs |]. split; [cregs |].
  apply cenv_per_ren; [cregs |]; apply cenv_per_shift; assumption.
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
  intros sigma; exists t; split; exists 1; intros [| m] Hm; try (inversion Hm; fail);
    destruct Ht as [-> | ->]; reflexivity.
Qed.

Lemma csem_true phi Gamma : csem_ctx phi Gamma -> csem_has_ty phi Gamma ttrue TBool.
Proof.
  intros HG; split; [apply csem_bool, HG |].
  intros delta rho rho' _ G G' _; apply cper_const; [left; reflexivity | exact G | exact G'].
Qed.

Lemma csem_false phi Gamma : csem_ctx phi Gamma -> csem_has_ty phi Gamma tfalse TBool.
Proof.
  intros HG; split; [apply csem_bool, HG |].
  intros delta rho rho' _ G G' _; apply cper_const; [right; reflexivity | exact G | exact G'].
Qed.

(** * [Π] and [Σ] types *)

(** The family, read under the environments extended by related
    arguments at a shifted stage and under a renaming. *)
Lemma csem_family phi Gamma A B B' delta rho rho' xi sigma a a' :
  csem_ty_eq phi (A :: Gamma) B B' ->
  Instances.sat delta phi -> cereg rho -> cereg rho' -> cenv_per Gamma delta rho rho' ->
  cper A (cenv_ren xi (cenv_shift sigma rho)) (dcomp sigma delta) a a' ->
  cteq B (ccons a (cenv_ren xi (cenv_shift sigma rho))) (dcomp sigma delta)
    B' (ccons a' (cenv_ren xi (cenv_shift sigma rho'))) (dcomp sigma delta).
Proof.
  intros (_ & HB) Hs G G' E Ha.
  destruct (csem_kripke _ _ _ _ _ xi sigma Hs G G' E) as (Hs' & G1 & G1' & E1).
  destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
  apply HB; [exact Hs' | apply cereg_ccons; assumption | apply cereg_ccons; assumption |].
  split; [exact E1 | exact Ha].
Qed.

Lemma csem_ty_pi phi Gamma A A' B B' :
  csem_ty_eq phi Gamma A A' -> csem_ty_eq phi (A :: Gamma) B B' ->
  csem_ty_eq phi Gamma (TPi A B) (TPi A' B').
Proof.
  intros (HG & HA) HB; split; [exact HG |]; intros delta rho rho' Hs G G' E; split.
  - intros xi sigma.
    destruct (csem_kripke _ _ _ _ _ xi sigma Hs G G' E) as (Hs' & G1 & G1' & E1).
    apply HA; assumption.
  - intros xi sigma a a' Ha; exact (csem_family _ _ _ _ _ _ _ _ _ _ _ _ HB Hs G G' E Ha).
Qed.

Lemma csem_ty_sigma phi Gamma A A' B B' :
  csem_ty_eq phi Gamma A A' -> csem_ty_eq phi (A :: Gamma) B B' ->
  csem_ty_eq phi Gamma (TSigma A B) (TSigma A' B').
Proof.
  intros (HG & HA) HB; split; [exact HG |]; intros delta rho rho' Hs G G' E.
  split; [apply HA; assumption |].
  split.
  { intros a a' Ha; destruct (cper_reg _ _ _ _ _ Ha) as (Ra & Ra').
    apply (proj2 HB); [exact Hs | apply cereg_ccons; assumption | apply cereg_ccons; assumption |].
    split; [exact E | exact Ha]. }
  split.
  - intros xi sigma.
    destruct (csem_kripke _ _ _ _ _ xi sigma Hs G G' E) as (Hs' & G1 & G1' & E1).
    apply HA; assumption.
  - intros xi sigma a a' Ha; exact (csem_family _ _ _ _ _ _ _ _ _ _ _ _ HB Hs G G' E Ha).
Qed.

(** * Absurd and split hypotheses *)

(** No stage satisfies hypotheses that entail [0 = 1]. *)
Lemma sat_entails_bot delta phi : Instances.sat delta phi -> entails phi cbot -> False.
Proof. intros Hs H; exact (Semantics.consistent (Instances.sat_entails _ _ _ Hs H)). Qed.

(** A stage that satisfies hypotheses that entail a disjunction
    satisfies one of its sides with them. *)
Lemma sat_split delta phi a b : Instances.sat delta phi -> entails phi (cor a b) ->
  Instances.sat delta (a :: phi) \/ Instances.sat delta (b :: phi).
Proof.
  intros Hs H.
  destruct (Decision.entails_nil_or _ _ (Instances.sat_entails _ _ _ Hs H)) as [Ha | Hb];
    [left | right]; apply Instances.sat_cons; assumption.
Qed.

Lemma csem_ty_absurd phi Gamma A B :
  csem_ctx phi Gamma -> entails phi cbot -> csem_ty_eq phi Gamma A B.
Proof.
  intros HG Hb; split; [exact HG |].
  intros delta rho rho' Hs; exfalso; exact (sat_entails_bot _ _ Hs Hb).
Qed.

Lemma csem_tm_absurd phi Gamma t u A :
  csem_ctx phi Gamma -> entails phi cbot -> csem_tm_eq phi Gamma t u A.
Proof.
  intros HG Hb; split; [apply csem_ty_absurd; assumption |].
  intros delta rho rho' Hs; exfalso; exact (sat_entails_bot _ _ Hs Hb).
Qed.

Lemma csem_ty_split phi Gamma A B a b :
  csem_ctx phi Gamma -> entails phi (cor a b) ->
  csem_ty_eq (a :: phi) Gamma A B -> csem_ty_eq (b :: phi) Gamma A B ->
  csem_ty_eq phi Gamma A B.
Proof.
  intros HG Hab (_ & Ha) (_ & Hb); split; [exact HG |].
  intros delta rho rho' Hs; destruct (sat_split _ _ _ _ Hs Hab) as [H | H];
    [apply Ha, H | apply Hb, H].
Qed.

Lemma csem_tm_split phi Gamma t u A a b :
  csem_ctx phi Gamma -> entails phi (cor a b) ->
  csem_tm_eq (a :: phi) Gamma t u A -> csem_tm_eq (b :: phi) Gamma t u A ->
  csem_tm_eq phi Gamma t u A.
Proof.
  intros HG Hab (Wa & Ha) (Wb & Hb); split; [exact (csem_ty_split _ _ _ _ _ _ HG Hab Wa Wb) |].
  intros delta rho rho' Hs; destruct (sat_split _ _ _ _ Hs Hab) as [H | H];
    [apply Ha, H | apply Hb, H].
Qed.
