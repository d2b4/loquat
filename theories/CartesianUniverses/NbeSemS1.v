(** The semantic rules of C4's completeness model for the circle (C4's
    Norm, part (n3d8d4a), docs/plans/c4-norm.md): its formation,
    [base], [loop] at equal dimensions, and [loop] at an endpoint equal
    to [base] (NbeSemJudg.v states the judgments). The rules of
    [s1ind] rest on the fundamental lemma's induction on [s1per].

    Source: Written here, following C3's NbeSemS1.v (CartesianCircle),
    its rules named above, which follow Sterling and Angiuli, arXiv
    2101.11479v2, Fig. 10 (p. 21), through C3's Typing.v. Departures:
    C3's relation at the circle is a clause of [cper]; C4's is
    [s1_rel], the relation of a derivation by [teq_s1] (NbePer.v), and
    [cper] at the circle is read through that derivation
    ([cper_s1_iff]); C3's [cs1] and [crnf_comp_eq] are C4's [s1per]
    (NbePerS1.v) and [crnf_ext] (NbeExtReadings.v).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianInterval.Instances, CartesianInterval.Entailment,
    CartesianInterval.Decision, CartesianInterval.InstanceLaws,
    CartesianUniverses.NbeSemForm, CartesianUniverses.NbeExtReadings, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianInterval Require Import Entailment Decision InstanceLaws.
From Loquat.CartesianUniverses Require Export NbeSemForm.
From Loquat.CartesianUniverses Require Import NbeExtReadings.
Import ListNotations.

(** * The relation at the circle *)

Lemma cper_s1_iff rho delta c c' : cereg rho -> cper TS1 rho delta c c' <-> s1_rel c c'.
Proof.
  intros G; exact (cper_iff 0 _ _ _ _ _ _ _ c c' G G (teq_s1 _ _ rho delta rho delta _ (releq_refl _))).
Qed.

(** * Normal forms at the circle *)

(** Two regular computations that read the same normal form at each
    stage, from some fuel on, and keep it at later stages if it is
    [base] or [loop], are equal at the circle. *)
Lemma cper_s1_nf rho delta c c' : cereg rho -> creg c -> creg c' ->
  (forall sigma, exists t, crnf (comp_shift sigma c) t /\ crnf (comp_shift sigma c') t /\
     cs1stab (comp_shift sigma c) t /\ cs1stab (comp_shift sigma c') t) ->
  cper TS1 rho delta c c'.
Proof.
  intros G R R' H; apply (cper_s1_iff _ _ _ _ G); split; [exact R | split; [exact R' |]].
  intros sigma; destruct (H sigma) as (t & E & E' & S & S'); exact (s1per_nf _ _ t E E' S S').
Qed.

Lemma rloop_s1nf r : rloop r = RNf (s1nf r).
Proof. destruct r; reflexivity. Qed.

(** A computation that reads [loop] at [R]'s instance at each stage
    reads it as a normal form, and keeps it at later stages. *)
Lemma cs1_loop_at c R : (forall m sigma, c (S m) sigma = rloop (dsubst sigma R)) ->
  forall sigma, crnf (comp_shift sigma c) (s1nf (dsubst sigma R)) /\
    cs1stab (comp_shift sigma c) (s1nf (dsubst sigma R)).
Proof.
  intros H sigma; split; [| intros _ s]; exists 1; intros [| m] Hm; try (inversion Hm; fail);
    cbv [comp_shift vshift]; rewrite H, rloop_s1nf, !dsubst_dcomp, dsubst_id; [reflexivity |].
  destruct (dsubst sigma R); reflexivity.
Qed.

(** A computation that reads [loop] at [R]'s instance at every stage
    reads it so as [cs1] asks, and two such are related at the circle. *)
Lemma cs1stab_loop_at Y R : creg Y -> (forall s, crnf (comp_shift s Y) (s1nf (dsubst s R))) ->
  forall s, cs1stab (comp_shift s Y) (s1nf (dsubst s R)).
Proof.
  intros RY H s _ s'.
  replace (s1act s' (s1nf (dsubst s R))) with (s1nf (dsubst (dcomp s' s) R))
    by (rewrite dsubst_dcomp; destruct (dsubst s R); reflexivity).
  exact (crnf_ext _ _ _ (comp_eq_sym _ _ (comp_eq_shift_comp s' s _ RY)) (H _)).
Qed.

Lemma cper_loop_at rho0 delta0 Y Z R : cereg rho0 -> creg Y -> creg Z ->
  (forall s, crnf (comp_shift s Y) (s1nf (dsubst s R))) ->
  (forall s, crnf (comp_shift s Z) (s1nf (dsubst s R))) ->
  cper TS1 rho0 delta0 Y Z.
Proof.
  intros G RY RZ HY HZ; apply cper_s1_nf; [exact G | exact RY | exact RZ |].
  intros s; exists (s1nf (dsubst s R)).
  split; [apply HY | split; [apply HZ | split; apply cs1stab_loop_at; assumption]].
Qed.

(** [loop] at the dimensions [r] and [r'] reads one normal form at each
    stage where they are equal. *)
Lemma cper_loop r r' rho rho' delta : cereg rho -> cereg rho' ->
  dsubst delta r = dsubst delta r' ->
  cper TS1 rho delta (ceval (tloop r) rho delta) (ceval (tloop r') rho' delta).
Proof.
  intros G G' E.
  pose proof (fun s => proj1 (cs1_loop_at (ceval (tloop r) rho delta) (dsubst delta r)
    (fun m s => eq_refl) s)) as C.
  pose proof (fun s => proj1 (cs1_loop_at (ceval (tloop r') rho' delta) (dsubst delta r')
    (fun m s => eq_refl) s)) as C'.
  rewrite <- E in C'; exact (cper_loop_at _ _ _ _ _ G (creg_eval _ _ _ G) (creg_eval _ _ _ G') C C').
Qed.

(** * The rules *)

Lemma csem_s1 phi Gamma : csem_ctx phi Gamma -> csem_wf_ty phi Gamma TS1.
Proof.
  intros HG; split; [exact HG |]; exists 0; intros.
  exists s1_rel; apply teq_s1, releq_refl.
Qed.

Lemma csem_base phi Gamma : csem_ctx phi Gamma -> csem_has_ty phi Gamma tbase TS1.
Proof.
  intros HG; split; [apply csem_s1, HG |].
  intros delta tau rho tau' rho' _ G G' _; apply cper_s1_nf;
    [exact G | apply creg_eval, G | apply creg_eval, G' |].
  intros sigma; exists tbase; repeat split; try intros _ s; exists 1; intros [| m] Hm;
    try (inversion Hm; fail); reflexivity.
Qed.

Lemma csem_loop phi Gamma r r' : csem_ctx phi Gamma -> entails phi (ceq r r') ->
  csem_tm_eq phi Gamma (tloop r) (tloop r') TS1.
Proof.
  intros HG Hr; split; [apply csem_s1, HG |].
  intros delta tau rho tau' rho' Hs G G' _; apply cper_loop; [exact G | exact G' |].
  exact (sat_entails_eq _ _ _ _ Hs Hr).
Qed.

Lemma csem_loop_r phi Gamma r : csem_ctx phi Gamma -> csem_has_ty phi Gamma (tloop r) TS1.
Proof.
  intros HG; apply csem_loop; [exact HG | apply Entailment.E_refl].
Qed.

Lemma csem_loop_end phi Gamma r : csem_ctx phi Gamma ->
  entails phi (cor (ceq r d0) (ceq r d1)) -> csem_tm_eq phi Gamma (tloop r) tbase TS1.
Proof.
  intros HG Hr; split; [apply csem_s1, HG |].
  intros delta tau rho tau' rho' Hs G G' _; apply cper_s1_nf;
    [exact G | apply creg_eval, G | apply creg_eval, G' |].
  assert (Er : dsubst delta r = d0 \/ dsubst delta r = d1).
  { destruct (split_stage _ _ _ _ Hs Hr) as [(E & _) | (_ & Hb)].
    - left; exact (decide_nil_eq _ _ E).
    - right; apply decide_nil_eq, decide_complete.
      exact (Instances.sat_entails _ _ (ceq r d1) Hb (entails_head _ _)). }
  intros sigma; exists tbase.
  destruct (cs1_loop_at (ceval (tloop r) rho delta) (dsubst delta r) (fun m s => eq_refl) sigma)
    as (C & S).
  replace (s1nf (dsubst sigma (dsubst delta r))) with tbase in C, S
    by (destruct Er as [-> | ->]; reflexivity).
  repeat split; try assumption; try intros _ s; exists 1; intros [| m] Hm;
    try (inversion Hm; fail); reflexivity.
Qed.

(** [loop] at [1] is equal to [base] in the empty context. *)
Example csem_loop_d1 : csem_tm_eq [] [] (tloop d1) tbase TS1.
Proof.
  apply csem_loop_end; [apply csem_ctx_nil | apply Entailment.E_or_r, Entailment.E_refl].
Qed.
