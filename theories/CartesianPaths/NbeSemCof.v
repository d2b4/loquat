(** The rules of C1b's judgments for its cofibrations, in the semantic
    judgments of NbeSemantic.v: absurd hypotheses, and a split by a
    disjunction, its readings where one side is entailed, its η rule
    and its congruence.

    Source: Written here, following CartesianPaths_SNe's Completeness.v
    (C1b-SNe), whose source is Hu, Jang and Pientka, Normalization by
    evaluation for modal dependent type theory, JFP 33, 2023, §6.4
    (Theorem 6.7, p. 29). C1b-SNe has no cofibrations. A split is read
    by deciding its first cofibration (NbeRules.v), so the rules that
    read it need the equation of its branches where both cofibrations
    hold, which its typing has and its semantic typing does not;
    [split_coh] carries it from the split's typing, through conversion,
    to the fundamental lemma.

    System: CartesianPaths. Layer: algorithms.
    Dependencies: CartesianPaths.NbeSemantic, CartesianPaths.NbeComEq,
    CartesianPaths.Fundamental, CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianPaths Require Export NbeSemantic.
From Loquat.CartesianPaths Require Import NbeComEq Fundamental.
Import ListNotations.

(** * Absurd hypotheses *)

Lemma fund_T_abort phi Gamma A : entails phi cbot -> sem_has_ty phi Gamma abort A.
Proof. intros H rho delta _; split; [apply sem_absurd | apply nat_absurd]; exact H. Qed.

Lemma fund_TE_absurd phi Gamma A B :
  entails phi cbot -> sem_wf_ty phi Gamma A -> sem_wf_ty phi Gamma B ->
  sem_ty_eq phi Gamma A B.
Proof.
  intros H HA HB rho delta Hg; split; [| split]; auto.
  intros sigma Hs; destruct (sat_absurd _ _ Hs H).
Qed.

Lemma fund_E_absurd phi Gamma t A :
  entails phi cbot -> sem_has_ty phi Gamma t A -> sem_tm_eq phi Gamma t abort A.
Proof.
  intros H Ht; apply sem_tm_eq_intro; [exact Ht |].
  intros rho delta _ sigma Hs; destruct (sat_absurd _ _ Hs H).
Qed.

(** * Splits *)

(** [split_coh φ Γ t]: if [t] is a split, its cofibrations cover [φ]
    and its branches read equal where both hold. *)
Definition split_coh phi Gamma t : Prop :=
  forall a t1 b u, t = tsplit a t1 b u ->
  entails phi (cor a b) /\
  forall rho delta, nbe_env phi Gamma rho delta ->
  forall sigma, Fundamental.sat (dcomp sigma delta) (b :: a :: phi) ->
    req (eval t1 rho delta sigma) (eval u rho delta sigma).

Lemma fund_T_split phi Gamma A a t b u :
  entails phi (cor a b) ->
  sem_has_ty (a :: phi) Gamma t A -> sem_has_ty (b :: phi) Gamma u A ->
  sem_tm_eq (b :: a :: phi) Gamma t u A ->
  sem_has_ty phi Gamma (tsplit a t b u) A.
Proof.
  intros Hab Ht Hu Htu rho delta Hg.
  destruct (Ht _ _ (nbe_env_cof _ a _ _ _ Hg)) as [Tt Nt],
    (Hu _ _ (nbe_env_cof _ b _ _ _ Hg)) as [Tu Nu].
  split; [exact (sem_split _ _ _ _ _ _ _ _ _ Hab Tt Tu) |].
  apply nat_split; auto.
  apply (Htu _ _ (nbe_env_cof _ _ _ _ _ (nbe_env_cof _ _ _ _ _ Hg))).
Qed.

Lemma coh_T_split phi Gamma A a t b u :
  entails phi (cor a b) -> sem_tm_eq (b :: a :: phi) Gamma t u A ->
  split_coh phi Gamma (tsplit a t b u).
Proof.
  intros Hab Htu a' t' b' u' E; injection E as <- <- <- <-; split; [exact Hab |].
  intros rho delta Hg; apply (Htu _ _ (nbe_env_cof _ _ _ _ _ (nbe_env_cof _ _ _ _ _ Hg))).
Qed.

Lemma fund_TE_split phi Gamma A B a b :
  entails phi (cor a b) -> sem_wf_ty phi Gamma A -> sem_wf_ty phi Gamma B ->
  sem_ty_eq (a :: phi) Gamma A B -> sem_ty_eq (b :: phi) Gamma A B ->
  sem_ty_eq phi Gamma A B.
Proof.
  intros Hab HA HB Ha Hb rho delta Hg; split; [| split]; auto.
  intros sigma Hs; destruct (split_stage _ _ _ _ Hs Hab) as [[_ Hs'] | [_ Hs']];
    [apply (Ha _ _ (nbe_env_cof _ _ _ _ _ Hg)) | apply (Hb _ _ (nbe_env_cof _ _ _ _ _ Hg))];
    exact Hs'.
Qed.

Lemma fund_E_split_l phi Gamma A a t b u :
  sem_has_ty phi Gamma (tsplit a t b u) A -> entails phi a ->
  sem_tm_eq phi Gamma (tsplit a t b u) t A.
Proof.
  intros H Ha; apply sem_tm_eq_intro; [exact H |].
  intros rho delta _ sigma Hs; exact (eval_split_l _ _ _ _ _ _ _ _ Hs Ha).
Qed.

Lemma fund_E_split_r phi Gamma A a t b u :
  sem_has_ty phi Gamma (tsplit a t b u) A -> split_coh phi Gamma (tsplit a t b u) ->
  entails phi b -> sem_tm_eq phi Gamma (tsplit a t b u) u A.
Proof.
  intros H Hc Hb; apply sem_tm_eq_intro; [exact H |].
  intros rho delta Hg sigma Hs; apply (eval_split_r phi); [exact Hs | exact Hb |].
  exact (proj2 (Hc _ _ _ _ eq_refl) _ _ Hg sigma).
Qed.

Lemma fund_E_split_eta phi Gamma A a t b :
  sem_has_ty phi Gamma t A -> sem_tm_eq phi Gamma t (tsplit a t b t) A.
Proof.
  intros H; apply sem_tm_eq_intro; [exact H |].
  intros rho delta _ sigma _; simpl; destruct (decide _ _); apply req_refl.
Qed.

Lemma fund_E_split phi Gamma A a a' t t' b b' u u' :
  sem_has_ty phi Gamma (tsplit a t b u) A -> split_coh phi Gamma (tsplit a t b u) ->
  entails (a :: phi) a' -> entails (a' :: phi) a ->
  entails (b :: phi) b' -> entails (b' :: phi) b ->
  sem_tm_eq (a :: phi) Gamma t t' A -> sem_tm_eq (b :: phi) Gamma u u' A ->
  sem_tm_eq phi Gamma (tsplit a t b u) (tsplit a' t' b' u') A.
Proof.
  intros H Hc Ha Ha' _ _ Ht Hu; apply sem_tm_eq_intro; [exact H |].
  intros rho delta Hg sigma Hs; simpl.
  rewrite <- (decide_iff _ _ (stage_iff _ _ _ _ Hs Ha Ha')).
  destruct (split_stage _ _ _ _ Hs (proj1 (Hc _ _ _ _ eq_refl))) as [[-> Hs'] | [-> Hs']];
    [apply (Ht _ _ (nbe_env_cof _ _ _ _ _ Hg)) | apply (Hu _ _ (nbe_env_cof _ _ _ _ _ Hg))];
    exact Hs'.
Qed.
