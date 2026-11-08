(** The facts that the irrelevance of C5's equality of type closures
    (NbePerIrrel.v) rests on: a monotone computation that reads a
    neutral code reads no code; the environment of a monotone
    computation's codes is monotone; the relations of [teq_] hold of
    regular computations only; and a derivation whose left closure is
    at its head may be taken with its right closure at its head too. A
    part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following the first sections of C4's
    NbePerIrrel.v (CartesianUniverses), split from the irrelevance
    theorem by subject.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import Arith.
From Loquat.CartesianTarget Require Export NbePerLevels.

(** * Readings of codes *)

(** A monotone computation that reads a neutral code at a stage reads
    no code there. *)
Lemma ccne_ccode c sigma e A delta : cmono c -> ccne c sigma e -> ~ ccode c sigma A delta.
Proof.
  intros Hc (m & E) (m' & rho & E').
  pose proof (Hc m (max m m') (Nat.le_max_l _ _) sigma) as H1.
  pose proof (Hc m' (max m m') (Nat.le_max_r _ _) sigma) as H2.
  rewrite E in H1; rewrite E' in H2; cbn in H1; rewrite H1 in H2; exact H2.
Qed.

(** The environment of a monotone computation's codes is monotone. *)
Lemma cenv_mono_code c sigma : cmono c -> cenv_mono (ccode_env c sigma).
Proof.
  intros Hc k m m' Hm tau; unfold ccode_env, rd_cenv.
  pose proof (Hc m m' Hm sigma) as H.
  destruct (c m sigma); try exact I.
  destruct (c m' sigma); try contradiction.
  apply H.
Qed.

(** A regular computation is monotone. *)
Lemma creg_mono c : creg c -> cmono c.
Proof. intros [H _]; exact H. Qed.

(** [TEl t] is at its head where [t] reads a neutral code. *)
Lemma lhead_ne t rho delta e :
  cenv_mono rho -> ccne (ceval t rho delta) dvar e -> lhead (TEl t) rho delta.
Proof. intros Hr H A1 delta1; apply (ccne_ccode _ _ e); [apply cmono_eval |]; assumption. Qed.

(** * Regularity of the relations *)

Section Laws.

Variables (l : nat) (U : nat -> crel).

(** The relations at the universes below the level hold of regular
    computations only. *)
Hypothesis U_creg : forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c'.

Lemma teq_creg A rho delta A' rho' delta' R :
  teq_ l U A rho delta A' rho' delta' R -> forall c c', R c c' -> creg c /\ creg c'.
Proof.
  induction 1; intros c c' Hc;
    try match goal with H : releq _ _ |- _ => apply H in Hc end;
    unfold bool_rel, s1_rel, nat_rel, empty_rel, unit_rel in Hc; try tauto.
  - eapply U_creg; eassumption.
  - eauto.
  - eauto.
  - destruct (proj1 H) as (A1 & delta1 & Hc0); eauto.
  - destruct (proj1 H0) as (A1 & delta1 & Hc0); eauto.
Qed.

(** * Moving a right closure to its head *)

(** A derivation whose left closure is at its head relates it to a
    closure at its head, by unfolding the right closure. *)
Lemma teq_rhead A rho delta A' rho' delta' R :
  teq_ l U A rho delta A' rho' delta' R -> cenv_mono rho' -> lhead A rho delta ->
  exists A2 rho2 delta2, cenv_mono rho2 /\ lhead A2 rho2 delta2 /\
    teq_ l U A rho delta A2 rho2 delta2 R.
Proof.
  induction 1; intros Hr' Hl.
  all: try solve [eexists; exists rho', delta'; split; [eassumption | split; [| econstructor; eassumption]];
                  (exact I || assumption)].
  - unfold lhead in Hl; congruence.
  - exact (IHteq_ Hr' Hl).
  - destruct (proj1 H) as (A1 & delta1 & Hc0); destruct (Hl _ _ Hc0).
  - destruct (proj1 H0) as (A1 & delta1 & Hc0).
    exact (H2 _ _ Hc0 (cenv_mono_code _ _ (cmono_eval _ _ _ Hr')) Hl).
  - exists (TEl t'), rho', delta'; split; [exact Hr' | split; [| eapply teq_ne; eassumption]].
    destruct H as (e & e' & _ & He' & _).
    apply (lhead_ne _ _ _ e' Hr' He').
Qed.

End Laws.
