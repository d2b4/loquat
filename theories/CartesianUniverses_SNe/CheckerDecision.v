(** Decision of C4-SNe's judgments of well-formedness and typing: the
    checker of Checker.v is sound and complete, so it decides
    well-formed contexts, well-formed types in a well-formed context,
    typing at a well-formed type, and whether a term has a type.

    Source: Written here, after CartesianPaths_SNe.CheckerDecision
    (C1b-SNe).

    System: CartesianUniverses_SNe. Layer: algorithms.
    Dependencies: CartesianUniverses_SNe.CheckerComplete, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianUniverses_SNe Require Export CheckerComplete.
Import ListNotations.

(** * Decision *)

Fixpoint check_ctx (Gamma : list ty) : bool :=
  match Gamma with
  | [] => true
  | A :: Gamma => check_ctx Gamma && check_ty Gamma A
  end.

Theorem check_ty_spec Gamma A : wf_ctx Gamma -> check_ty Gamma A = true <-> wf_ty Gamma A.
Proof.
  intros HG; split; [exact (check_ty_sound _ _ HG) |].
  exact (proj1 (checker_complete_k _) _ _ (le_n _)).
Qed.

Theorem check_ctx_spec Gamma : check_ctx Gamma = true <-> wf_ctx Gamma.
Proof.
  induction Gamma as [| A Gamma IH]; simpl; split; intros H.
  - apply C_nil.
  - reflexivity.
  - apply andb_prop in H as [HG HA]; apply IH in HG.
    exact (C_cons _ _ HG (proj1 (check_ty_spec _ _ HG) HA)).
  - inversion H; subst; apply andb_true_intro; split; [now apply IH |].
    now apply (check_ty_spec _ _ H2).
Qed.

Theorem infer_complete Gamma t B :
  has_ty Gamma t B -> exists A, infer Gamma t = Some A /\ ty_eq Gamma A B.
Proof. apply (proj2 (checker_complete_k _) t (le_n _)). Qed.

Theorem check_spec Gamma t A : wf_ty Gamma A -> check Gamma t A = true <-> has_ty Gamma t A.
Proof.
  intros HA; pose proof (proj1 (proj2 judg_wf_ctx) _ _ HA) as HG; split.
  - exact (check_sound _ _ _ HG HA).
  - intros Ht; exact (against_complete _ _ _ _ (proj2 (checker_complete_k _) t (le_n _)) Ht HA).
Qed.

Definition wf_ctx_dec Gamma : {wf_ctx Gamma} + {~ wf_ctx Gamma}.
Proof.
  destruct (check_ctx Gamma) eqn:E; [left | right]; rewrite <- check_ctx_spec;
    [exact E | congruence].
Defined. (* computes: a decider, run by reduction *)

Definition wf_ty_dec Gamma A : wf_ctx Gamma -> {wf_ty Gamma A} + {~ wf_ty Gamma A}.
Proof.
  intros HG; destruct (check_ty Gamma A) eqn:E; [left | right];
    rewrite <- (check_ty_spec _ _ HG); [exact E | congruence].
Defined. (* computes: a decider, run by reduction *)

Definition has_ty_dec Gamma t A : wf_ty Gamma A -> {has_ty Gamma t A} + {~ has_ty Gamma t A}.
Proof.
  intros HA; destruct (check Gamma t A) eqn:E; [left | right];
    rewrite <- (check_spec _ _ _ HA); [exact E | congruence].
Defined. (* computes: a decider, run by reduction *)

Definition typable_dec Gamma t :
  wf_ctx Gamma -> {exists A, has_ty Gamma t A} + {~ exists A, has_ty Gamma t A}.
Proof.
  intros HG; destruct (infer Gamma t) as [A |] eqn:E.
  - left; exists A; exact (proj1 (infer_sound _ _ _ HG E)).
  - right; intros (B & Ht); destruct (infer_complete _ _ _ Ht) as (A & E' & _); congruence.
Defined. (* computes: a decider, run by reduction *)

(** * Examples *)

(** The context of a path [p] in the universe, from the code of
    [bool] to that of a path type, is well formed. *)
Example wf_ctx_p_checked : wf_ctx ctx_p.
Proof. apply check_ctx_spec; vm_compute; reflexivity. Qed.

(** [Λx.true] is a path from [true] to [true] in the decoding of
    [p 0], the decoding of the code of [bool]. *)
Example has_ty_refl_El_p0 :
  has_ty ctx_p (plam ttrue) (TPath (TEl (papp (var 0) d0)) ttrue ttrue).
Proof.
  apply check_spec; [| vm_compute; reflexivity].
  apply check_ty_spec; [exact wf_ctx_p | vm_compute; reflexivity].
Qed.
