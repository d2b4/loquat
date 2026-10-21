(** The semantic judgments of C1b's model in the domain of its
    evaluation, under cofibration hypotheses, and the rules of C1b's
    judgments that need no type former and no cofibration: variables,
    booleans, conversion and equivalence. A type is
    read well formed and natural, and a term well typed and natural,
    at every environment that fits the context and is natural; an
    equation asks the two sides to read equal at the stages that
    satisfy the hypotheses.

    Source: Written here, following CartesianPaths_SNe's Completeness.v
    (C1b-SNe), whose source is Hu, Jang and Pientka, Normalization by
    evaluation for modal dependent type theory, JFP 33, 2023, §6.4
    (Theorem 6.7, p. 29). Departures from C1b-SNe:
    - Values are asked to be natural (NbeNatural.v) and types natural
      (NbeTypeNatural.v), since the model's [if] needs a natural
      scrutinee.
    - Under absurd hypotheses equal types may have different shapes,
      so a conversion compares shapes only at a stage that satisfies
      the hypotheses, where the readings of the types decide them.

    System: CartesianPaths. Layer: algorithms.
    Dependencies: CartesianPaths.NbeEnv, CartesianPaths.NbeTypeNatural,
    CartesianPaths.Fundamental, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianPaths Require Export NbeEnv NbeTypeNatural.
From Loquat.CartesianPaths Require Import Fundamental.
Import ListNotations.

(** * Semantic judgments *)

Definition nbe_env (phi : list cof) (Gamma : list ty) (rho : nat -> val)
  (delta : stage) : Prop :=
  nbe_good phi Gamma rho delta /\ nbe_natural phi Gamma rho delta.

Definition sem_ty (phi : list cof) (delta : stage) (A : ty) (rho : nat -> val)
  : Prop :=
  wf phi delta (shape_of A) (evalty A rho delta) /\
  tnatural phi delta (shape_of A) (evalty A rho delta).

Definition sem_tm (phi : list cof) (delta : stage) (t : tm) (A : ty)
  (rho : nat -> val) : Prop :=
  typed phi delta (shape_of A) (evalty A rho delta) (eval t rho delta) /\
  natural phi delta (shape_of A) (eval t rho delta).

Definition sem_wf_ty phi Gamma A : Prop :=
  forall rho delta, nbe_env phi Gamma rho delta -> sem_ty phi delta A rho.

Definition sem_has_ty phi Gamma t A : Prop :=
  forall rho delta, nbe_env phi Gamma rho delta -> sem_tm phi delta t A rho.

Definition sem_ty_eq phi Gamma A B : Prop :=
  forall rho delta, nbe_env phi Gamma rho delta ->
  sem_ty phi delta A rho /\ sem_ty phi delta B rho /\
  forall sigma, Fundamental.sat (dcomp sigma delta) phi ->
    rteq (evalty A rho delta sigma) (evalty B rho delta sigma).

Definition sem_tm_eq phi Gamma t u A : Prop :=
  forall rho delta, nbe_env phi Gamma rho delta ->
  sem_tm phi delta t A rho /\ sem_tm phi delta u A rho /\
  forall sigma, Fundamental.sat (dcomp sigma delta) phi ->
    req (eval t rho delta sigma) (eval u rho delta sigma).

Lemma nbe_env_cof phi a Gamma rho delta :
  nbe_env phi Gamma rho delta -> nbe_env (a :: phi) Gamma rho delta.
Proof. intros [Hg Hn]; split; [apply nbe_good_cof | apply nbe_natural_cof]; assumption. Qed.

(** * Shapes *)

(** Equal well-formed readings of types have one shape. *)
Lemma rwf_shape s s' A B : rwf s A -> rwf s' B -> rteq A B -> s = s'.
Proof.
  revert s' A B; induction s as [| s IH]; intros [| s'] [| L e0 e1] [| L' e0' e1'];
    simpl; try easy.
  intros (HL & _) (HL' & _) (HLL & _); f_equal; exact (IH s' _ _ (HL d0) (HL' d0) (HLL d0)).
Qed.

Lemma sem_ty_shape phi delta A B rho sigma :
  sem_ty phi delta A rho -> sem_ty phi delta B rho ->
  Fundamental.sat (dcomp sigma delta) phi ->
  rteq (evalty A rho delta sigma) (evalty B rho delta sigma) ->
  shape_of A = shape_of B.
Proof.
  intros [WA _] [WB _] Hs E; exact (rwf_shape _ _ _ _ (WA _ Hs) (WB _ Hs) E).
Qed.

(** * Conversion *)

Lemma sem_tm_conv phi delta t A B rho :
  sem_tm phi delta t A rho -> sem_ty phi delta A rho -> sem_ty phi delta B rho ->
  (forall sigma, Fundamental.sat (dcomp sigma delta) phi ->
     rteq (evalty A rho delta sigma) (evalty B rho delta sigma)) ->
  sem_tm phi delta t B rho.
Proof.
  intros [Ht Hn] HA HB E; split.
  - intros sigma Hs; rewrite <- (sem_ty_shape _ _ _ _ _ _ HA HB Hs (E _ Hs)).
    eapply rtyped_rteq; [apply Ht, Hs | apply E, Hs].
  - intros sigma tau Hs; rewrite <- (sem_ty_shape _ _ _ _ _ _ HA HB Hs (E _ Hs)).
    apply Hn, Hs.
Qed.

Lemma sem_tm_req phi delta t u A rho :
  sem_tm phi delta t A rho ->
  (forall sigma, Fundamental.sat (dcomp sigma delta) phi ->
     req (eval t rho delta sigma) (eval u rho delta sigma)) ->
  sem_tm phi delta u A rho.
Proof.
  intros [Ht Hn] E; split; [eapply typed_req | eapply natural_req]; eassumption.
Qed.

(** A rule whose conclusion is an equation, read from its left side's
    typing and the equality of the sides. *)
Lemma sem_tm_eq_intro phi Gamma t u A :
  sem_has_ty phi Gamma t A ->
  (forall rho delta, nbe_env phi Gamma rho delta ->
   forall sigma, Fundamental.sat (dcomp sigma delta) phi ->
     req (eval t rho delta sigma) (eval u rho delta sigma)) ->
  sem_tm_eq phi Gamma t u A.
Proof.
  intros Ht E rho delta Hg; split; [| split]; [apply Ht, Hg | | apply E, Hg].
  apply (sem_tm_req _ _ t); [apply Ht, Hg | apply E, Hg].
Qed.

Lemma fund_T_conv phi Gamma t A B :
  sem_has_ty phi Gamma t A -> sem_ty_eq phi Gamma A B -> sem_has_ty phi Gamma t B.
Proof.
  intros Ht HAB rho delta Hg; destruct (HAB _ _ Hg) as (HA & HB & E).
  exact (sem_tm_conv _ _ _ _ _ _ (Ht _ _ Hg) HA HB E).
Qed.

Lemma fund_E_conv phi Gamma t u A B :
  sem_tm_eq phi Gamma t u A -> sem_ty_eq phi Gamma A B -> sem_tm_eq phi Gamma t u B.
Proof.
  intros Htu HAB rho delta Hg.
  destruct (HAB _ _ Hg) as (HA & HB & E), (Htu _ _ Hg) as (Ht & Hu & Etu).
  split; [| split]; [exact (sem_tm_conv _ _ _ _ _ _ Ht HA HB E)
    | exact (sem_tm_conv _ _ _ _ _ _ Hu HA HB E) | exact Etu].
Qed.

(** * Variables and booleans *)

Lemma fund_T_var phi Gamma n A : in_ctx Gamma n A -> sem_has_ty phi Gamma (var n) A.
Proof.
  intros Hin rho delta [[_ Hg] Hn]; split; [exact (Hg _ _ Hin) | exact (Hn _ _ Hin)].
Qed.

Lemma fund_W_bool phi Gamma : sem_wf_ty phi Gamma TBool.
Proof. intros rho delta _; split; [intros sigma _; exact I | apply tnat_bool]. Qed.

Lemma fund_T_true phi Gamma : sem_has_ty phi Gamma ttrue TBool.
Proof. intros rho delta _; split; [intros sigma _; exact I | apply nat_const]. Qed.

Lemma fund_T_false phi Gamma : sem_has_ty phi Gamma tfalse TBool.
Proof. intros rho delta _; split; [intros sigma _; exact I | apply nat_const]. Qed.

(** * Equivalence *)

Lemma fund_TE_refl phi Gamma A : sem_wf_ty phi Gamma A -> sem_ty_eq phi Gamma A A.
Proof. intros HA rho delta Hg; split; [| split]; auto; intros; apply rteq_refl. Qed.

Lemma fund_TE_sym phi Gamma A B : sem_ty_eq phi Gamma A B -> sem_ty_eq phi Gamma B A.
Proof.
  intros H rho delta Hg; destruct (H _ _ Hg) as (H1 & H2 & H3).
  split; [| split]; auto; intros; apply rteq_sym; auto.
Qed.

Lemma fund_TE_trans phi Gamma A B C :
  sem_ty_eq phi Gamma A B -> sem_ty_eq phi Gamma B C -> sem_ty_eq phi Gamma A C.
Proof.
  intros H1 H2 rho delta Hg; destruct (H1 _ _ Hg) as (HA & _ & E1), (H2 _ _ Hg) as (_ & HC & E2).
  split; [| split]; auto; intros; eapply rteq_trans; eauto.
Qed.

Lemma fund_E_refl phi Gamma t A : sem_has_ty phi Gamma t A -> sem_tm_eq phi Gamma t t A.
Proof. intros H; apply sem_tm_eq_intro; [exact H | intros; apply req_refl]. Qed.

Lemma fund_E_sym phi Gamma t u A : sem_tm_eq phi Gamma t u A -> sem_tm_eq phi Gamma u t A.
Proof.
  intros H rho delta Hg; destruct (H _ _ Hg) as (H1 & H2 & H3).
  split; [| split]; auto; intros; apply req_sym; auto.
Qed.

Lemma fund_E_trans phi Gamma t u v A :
  sem_tm_eq phi Gamma t u A -> sem_tm_eq phi Gamma u v A -> sem_tm_eq phi Gamma t v A.
Proof.
  intros H1 H2 rho delta Hg; destruct (H1 _ _ Hg) as (Ht & _ & E1), (H2 _ _ Hg) as (_ & Hv & E2).
  split; [| split]; auto; intros; eapply req_trans; eauto.
Qed.
