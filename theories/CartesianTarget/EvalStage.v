(** Naturality of C5's evaluation in the stage: for an environment
    that reads equal stages alike, the value of a term shifted by a
    stage [τ] is the term's value under the environment and stage
    shifted by [τ]; so a value read at a stage is the term evaluated at
    that stage.

    Source: Written here, following C4's EvalStage.v
    (CartesianUniverses), with the cases of C5's new types and
    eliminators. As C4's, it is by induction on the fuel, and only
    evaluation needs it, the other functions working at one stage,
    where EvalStageExt.v's [eval_vrel] suffices.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianTarget Require Export EvalStageExt.

(** * Composition of stages *)

Lemma erel_venv_comp rho sigma sigma' tau :
  erel rho rho -> seq sigma sigma' ->
  erel (venv (dcomp sigma tau) rho) (venv sigma' (venv tau rho)).
Proof.
  intros H Hs k s s' Hk; apply H, seq_dcomp_assoc; assumption.
Qed.

Lemma vrel_shift_nat w w' sigma sigma' tau :
  vrel w w -> vrel (vshift tau w) w' -> seq sigma sigma' ->
  vrel (vshift (dcomp sigma tau) w) (vshift sigma' w').
Proof.
  intros W H Hs k k' Hk; unfold vshift.
  apply rrel_trans with (w (dcomp (dcomp k sigma) tau)).
  - apply W, seq_dcomp_assoc; apply seq_refl.
  - apply H, dcomp_seq; assumption.
Qed.

(** * Naturality *)

Theorem eval_nat n : forall t rho delta tau, erel rho rho ->
  vrel (vshift tau (eval n t rho delta)) (eval n t (venv tau rho) (dcomp tau delta)).
Proof.
  induction n as [| n IH]; intros t rho delta tau Hr; [intros ? ? _; reflexivity |].
  destruct (eval_vrel n)
    as (Hev & Hce & Hcs & Hci & Hnr & Hem & Hsr & Hid & _ & Hap & Hpa & Hif & Hs1 & _ & Hfs & Hsn
        & _ & _ & _ & _).
  assert (He : forall u, vrel (eval n u rho delta) (eval n u rho delta))
    by (intros u; apply Hev; [exact Hr | apply seq_refl]).
  destruct t as [k | | | C u v1 v2 | t | t u | t u | t | t | t | t r | A r r' a t b | | a t b u
                | a t b | a f g | | r | C b l x | l j | l | l | a b | a b | a a0 a1 | c t f b
                | a | | t | C z s t | C t | | t | t | C l r t | a p | A C c p | l | l | l
                | a b | a a0 a1];
    intros sigma sigma' Hs; unfold vshift; simpl;
    pose proof (erel_venv_comp _ _ _ tau Hr Hs) as Hc;
    assert (Hd : seq (dcomp (dcomp sigma tau) delta) (dcomp sigma' (dcomp tau delta)))
      by (apply seq_sym, seq_dcomp_assoc; [apply seq_sym, Hs | apply seq_refl]);
    pose proof (fun u => vrel_shift_nat _ _ _ _ _ (He u) (IH u rho delta tau Hr) Hs) as Hsh.
  - apply Hr, dcomp_seq; [exact Hs | apply seq_refl].
  - reflexivity.
  - reflexivity.
  - apply Hif; [exact Hc | exact Hd | apply Hsh ..].
  - repeat split; [exact Hd | exact Hc].
  - apply Hap; [exact (IH t rho delta tau Hr sigma sigma' Hs) | apply Hsh].
  - split; [exact (IH t rho delta tau Hr sigma sigma' Hs) |
            exact (IH u rho delta tau Hr sigma sigma' Hs)].
  - apply Hfs; exact (IH t rho delta tau Hr sigma sigma' Hs).
  - apply Hsn; [exact (IH t rho delta tau Hr sigma sigma' Hs) |].
    intros s s' Hs'; apply Hfs, (Hsh t), Hs'.
  - intros x; apply Hev; [exact Hc | apply dscons_seq, Hd | apply seq_refl].
  - assert (Er : dsubst (dcomp sigma tau) (dsubst delta r)
                 = dsubst sigma' (dsubst (dcomp tau delta) r))
      by (rewrite !dsubst_comp; apply dsubst_ext, Hd).
    rewrite Er; apply Hpa; exact (IH t rho delta tau Hr sigma sigma' Hs).
  - assert (Hc' : erel (venv dshift (venv (dcomp sigma tau) rho))
                    (venv dshift (venv sigma' (venv tau rho))))
      by (apply erel_venv; [exact Hc | apply seq_refl]).
    pose proof (dup_ext _ _ Hd) as Hu.
    destruct A as [| A B | A B | A a0 a1 | c T f B | | l | c | | | | A B | A a0 a1].
    * rewrite (dsubst_ext _ _ r Hd), (dsubst_ext _ _ r' Hd), (csubst_ext _ _ a Hd).
      destruct (dim_eqb _ _); [exact (IH b rho delta tau Hr sigma sigma' Hs) |].
      destruct (decide _ _); [apply Hev; [exact Hc' | exact Hu | apply seq_refl] |].
      apply rrel_stuck; [apply Hev; assumption |].
      exact (IH b rho delta tau Hr sigma sigma' Hs).
    * exact (IH _ rho delta tau Hr sigma sigma' Hs).
    * exact (IH _ rho delta tau Hr sigma sigma' Hs).
    * exact (IH _ rho delta tau Hr sigma sigma' Hs).
    * rewrite (csubst_ext _ _ c Hu); destruct (decide _ _);
        exact (IH _ rho delta tau Hr sigma sigma' Hs).
    * rewrite (dsubst_ext _ _ r Hd), (dsubst_ext _ _ r' Hd), (csubst_ext _ _ a Hd).
      destruct (dim_eqb _ _); [exact (IH b rho delta tau Hr sigma sigma' Hs) |].
      destruct (decide _ _); [apply Hev; [exact Hc' | exact Hu | apply seq_refl] |].
      simpl; repeat split; [apply Hev; assumption | exact (Hsh b)].
    * exact (IH _ rho delta tau Hr sigma sigma' Hs).
    * rewrite (dsubst_ext _ _ r Hd), (dsubst_ext _ _ r' Hd), (csubst_ext _ _ a Hd).
      destruct (dim_eqb _ _); [exact (IH b rho delta tau Hr sigma sigma' Hs) |].
      destruct (decide _ _); [apply Hev; [exact Hc' | exact Hu | apply seq_refl] |].
      apply Hce; [apply Hev; [exact Hc' | exact Hu | apply seq_refl] | exact Hc | exact Hd
                 | apply Hev; assumption | exact (Hsh b)].
    * rewrite (dsubst_ext _ _ r Hd), (dsubst_ext _ _ r' Hd), (csubst_ext _ _ a Hd).
      destruct (dim_eqb _ _); [exact (IH b rho delta tau Hr sigma sigma' Hs) |].
      destruct (decide _ _); [apply Hev; [exact Hc' | exact Hu | apply seq_refl] |].
      apply rrel_stuck_nat; [apply Hev; assumption |].
      exact (IH b rho delta tau Hr sigma sigma' Hs).
    * rewrite (dsubst_ext _ _ r Hd), (dsubst_ext _ _ r' Hd), (csubst_ext _ _ a Hd).
      destruct (dim_eqb _ _); [exact (IH b rho delta tau Hr sigma sigma' Hs) |].
      destruct (decide _ _); [apply Hev; [exact Hc' | exact Hu | apply seq_refl] |].
      apply rrel_stuck_empty; [apply Hev; assumption |].
      exact (IH b rho delta tau Hr sigma sigma' Hs).
    * reflexivity.
    * rewrite (dsubst_ext _ _ r Hd), (dsubst_ext _ _ r' Hd), (csubst_ext _ _ a Hd).
      destruct (dim_eqb _ _); [exact (IH b rho delta tau Hr sigma sigma' Hs) |].
      destruct (decide _ _); [apply Hev; [exact Hc' | exact Hu | apply seq_refl] |].
      apply Hcs; [exact Hc | exact Hd | apply Hev; assumption | exact (Hsh b)].
    * rewrite (dsubst_ext _ _ r Hd), (dsubst_ext _ _ r' Hd), (csubst_ext _ _ a Hd).
      destruct (dim_eqb _ _); [exact (IH b rho delta tau Hr sigma sigma' Hs) |].
      destruct (decide _ _); [apply Hev; [exact Hc' | exact Hu | apply seq_refl] |].
      apply Hci; [exact Hc | exact Hd | apply Hev; assumption | exact (Hsh b)].
  - reflexivity.
  - rewrite (csubst_ext _ _ a Hd); destruct (decide _ _);
      [exact (IH t rho delta tau Hr sigma sigma' Hs) |
       exact (IH u rho delta tau Hr sigma sigma' Hs)].
  - rewrite (csubst_ext _ _ a Hd); destruct (decide _ _);
      [exact (IH t rho delta tau Hr sigma sigma' Hs) |
       exact (IH b rho delta tau Hr sigma sigma' Hs)].
  - destruct n as [| m]; [reflexivity |]; simpl.
    destruct (eval_vrel m)
      as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hap' & _ & _ & _ & _ & Hfs' & _ & Hug' & _).
    rewrite (csubst_ext _ _ a Hd); destruct (decide _ _).
    + apply Hap'; [apply Hfs'; exact (IH f rho delta tau Hr sigma sigma' Hs) | apply Hsh].
    + apply Hug'; exact (IH g rho delta tau Hr sigma sigma' Hs).
  - reflexivity.
  - assert (Er : dsubst (dcomp sigma tau) (dsubst delta r)
                 = dsubst sigma' (dsubst (dcomp tau delta) r))
      by (rewrite !dsubst_comp; apply dsubst_ext, Hd).
    rewrite Er; destruct (dsubst sigma' _); reflexivity.
  - apply Hs1; [exact Hc | exact Hd | apply Hsh ..].
  - repeat split; [exact Hd | exact Hc].
  - repeat split; [exact Hd | exact Hc].
  - repeat split; [exact Hd | exact Hc].
  - repeat split; [exact Hd | exact Hc].
  - repeat split; [exact Hd | exact Hc].
  - repeat split; [exact Hd | exact Hc].
  - rewrite (csubst_ext _ _ c Hd); destruct (decide _ _);
      [exact (IH t rho delta tau Hr sigma sigma' Hs) | repeat split; [exact Hd | exact Hc]].
  - apply rrel_lift; exact (IH a rho delta tau Hr sigma sigma' Hs).
  - reflexivity.
  - apply rrel_succ; exact (IH t rho delta tau Hr sigma sigma' Hs).
  - apply Hnr; [exact Hc | exact Hd | apply Hsh ..].
  - apply Hem; [exact Hc | exact Hd | apply Hsh].
  - reflexivity.
  - exact (IH t rho delta tau Hr sigma sigma' Hs).
  - exact (IH t rho delta tau Hr sigma sigma' Hs).
  - apply Hsr; [exact Hc | exact Hd | apply Hsh].
  - rewrite (csubst_ext _ _ a Hd); split;
      [reflexivity | exact (IH p rho delta tau Hr sigma sigma' Hs)].
  - apply Hid; [exact Hc | exact Hd | apply Hsh].
  - repeat split; [exact Hd | exact Hc].
  - repeat split; [exact Hd | exact Hc].
  - repeat split; [exact Hd | exact Hc].
  - repeat split; [exact Hd | exact Hc].
  - repeat split; [exact Hd | exact Hc].
Qed.

(** A value read at the stage [σ] is the term evaluated at [σ]. *)
Corollary eval_stage n t rho delta sigma :
  erel rho rho ->
  rrel (eval n t rho delta sigma) (eval n t (venv sigma rho) (dcomp sigma delta) dvar).
Proof.
  intros Hr; apply rrel_trans with (eval n t rho delta (dcomp dvar sigma)).
  - apply (proj1 (eval_vrel n)); [exact Hr | apply seq_refl |].
    intros i; unfold dcomp; symmetry; apply dsubst_id.
  - exact (eval_nat n t rho delta sigma Hr dvar dvar (seq_refl _)).
Qed.
