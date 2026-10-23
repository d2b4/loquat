(** The semantic rules of C3's completeness model for the circle: its
    formation, [base], [loop] at equal dimensions, and [loop] at an
    endpoint equal to [base] (NbeSemJudg.v states the judgments). The
    rules of [s1ind] rest on the fundamental lemma's induction on
    [cs1].

    Source: Written here, after the rules of [bool] in NbeSemForm.v,
    with the circle's rules of C3's Typing.v ([W_s1], [T_base],
    [T_loop], [E_loop], [E_loop_end]), which follow Sterling and
    Angiuli, arXiv 2101.11479v2, Fig. 10 (p. 21). At a stage that
    satisfies the hypotheses, [loop] reads the same normal form at
    dimensions they equate, and [base] at an endpoint.

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianInterval.Instances, CartesianInterval.Entailment,
    CartesianInterval.Decision, CartesianInterval.InstanceLaws, CartesianCircle.NbeSemForm, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Instances.
From Loquat.CartesianInterval Require Import Entailment Decision InstanceLaws.
From Loquat.CartesianCircle Require Export NbeSemForm.
Import ListNotations.

(** * Normal forms at the circle *)

(** Two regular computations that read the same normal form at each
    stage, from some fuel on, are equal at the circle. *)
Lemma cper_s1_nf rho delta c c' : creg c -> creg c' ->
  (forall sigma, exists t, crnf (comp_shift sigma c) t /\ crnf (comp_shift sigma c') t) ->
  cper TS1 rho delta c c'.
Proof.
  intros R R' H; split; [exact R | split; [exact R' |]].
  intros sigma; destruct (H sigma) as (t & E & E'); exact (cs1_nf _ _ t E E').
Qed.

(** [loop] at the dimensions [r] and [r'] reads one normal form at each
    stage where they are equal. *)
Lemma cper_loop r r' rho rho' delta : cereg rho -> cereg rho' ->
  dsubst delta r = dsubst delta r' ->
  cper TS1 rho delta (ceval (tloop r) rho delta) (ceval (tloop r') rho' delta).
Proof.
  intros G G' E; apply cper_s1_nf; [apply creg_eval, G | apply creg_eval, G' |].
  intros sigma; exists (match rloop (dsubst (dcomp dvar sigma) (dsubst delta r)) with
                        | RNf t => t | _ => tbase end).
  split; exists 1; intros [| m] Hm; [inversion Hm | | inversion Hm |]; cbn; rewrite ?E;
    destruct (dsubst (dcomp dvar sigma) (dsubst delta r')); reflexivity.
Qed.

(** * The rules *)

Lemma csem_s1 phi Gamma : csem_ctx phi Gamma -> csem_wf_ty phi Gamma TS1.
Proof. intros HG; split; [exact HG | intros; exact I]. Qed.

Lemma csem_base phi Gamma : csem_ctx phi Gamma -> csem_has_ty phi Gamma tbase TS1.
Proof.
  intros HG; split; [apply csem_s1, HG |].
  intros delta tau rho tau' rho' _ G G' _; apply cper_s1_nf; [apply creg_eval, G | apply creg_eval, G' |].
  intros sigma; exists tbase; split; exists 1; intros [| m] Hm; [inversion Hm | reflexivity | inversion Hm | reflexivity].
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
  intros delta tau rho tau' rho' Hs G G' _; apply cper_s1_nf; [apply creg_eval, G | apply creg_eval, G' |].
  assert (Er : dsubst delta r = d0 \/ dsubst delta r = d1).
  { destruct (split_stage _ _ _ _ Hs Hr) as [(E & _) | (_ & Hb)].
    - left; exact (decide_nil_eq _ _ E).
    - right; apply decide_nil_eq, decide_complete.
      exact (Instances.sat_entails _ _ (ceq r d1) Hb (entails_head _ _)). }
  intros sigma; exists tbase; split; exists 1; intros [| m] Hm; try (inversion Hm; fail); cbn;
    [destruct Er as [-> | ->] |]; reflexivity.
Qed.

(** [loop] at [1] is equal to [base] in the empty context. *)
Example csem_loop_d1 : csem_tm_eq [] [] (tloop d1) tbase TS1.
Proof.
  apply csem_loop_end; [apply csem_ctx_nil | apply Entailment.E_or_r, Entailment.E_refl].
Qed.
