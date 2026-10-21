(** Decision of the judgments of C1b under cofibration hypotheses:
    well-formedness of contexts and of types, typing against a
    well-formed type, and typability, by the checker of Checker.v,
    sound (CheckerSound.v) and complete (CheckerComplete.v).

    Source: Written here, for the rules of [Typing.v], which follow
    Angiuli, Brunerie, Coquand, Harper, Hou (Favonia) and Licata,
    Syntax and models of Cartesian cubical type theory, Mathematical
    Structures in Computer Science 31, 2021, published version,
    §§2.4–2.13. Typing is decided against a type known to be well
    formed: C1b has no lemma that a typed term's type is well formed.

    System: CartesianPaths. Layer: algorithms.
    Dependencies: CartesianPaths.CheckerComplete,
    CartesianPaths.Normalization, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianPaths Require Export CheckerComplete.
From Loquat.CartesianPaths Require Import Normalization.
Import ListNotations.

(** * Decision *)

Fixpoint check_ctx (phi : list cof) (Gamma : list ty) : bool :=
  match Gamma with
  | [] => true
  | A :: Gamma => check_ctx phi Gamma && check_ty phi Gamma A
  end.

Theorem check_ty_spec phi Gamma A :
  wf_ctx phi Gamma -> check_ty phi Gamma A = true <-> wf_ty phi Gamma A.
Proof.
  intros HG; split; [exact (proj1 checker_sound _ _ _ HG) | exact (proj1 checker_complete _ _ _)].
Qed.

Theorem check_ctx_spec phi Gamma : check_ctx phi Gamma = true <-> wf_ctx phi Gamma.
Proof.
  induction Gamma as [| A Gamma IH]; simpl; split; intros H.
  - apply C_nil.
  - reflexivity.
  - apply andb_prop in H as [HG HA]; apply IH in HG.
    exact (C_cons _ _ _ HG (proj1 (check_ty_spec _ _ _ HG) HA)).
  - inversion H; subst; apply andb_true_intro; split; [now apply IH |].
    now apply (check_ty_spec _ _ _ H3).
Qed.

Theorem check_spec phi Gamma t A :
  wf_ty phi Gamma A -> check phi Gamma t A = true <-> has_ty phi Gamma t A.
Proof.
  intros HA; pose proof (proj1 (proj2 judg_wf_ctx) _ _ _ HA) as HG; split.
  - exact (use_check _ _ _ _ (proj2 checker_sound t) HG HA).
  - intros Ht; unfold check; now rewrite (proj2 (proj2 checker_complete t) _ _ _ Ht HA).
Qed.

Theorem infer_sound phi Gamma t A :
  wf_ctx phi Gamma -> infer phi Gamma t = Some A -> has_ty phi Gamma t A /\ wf_ty phi Gamma A.
Proof. intros HG E; exact (use_infer _ _ _ _ (proj2 checker_sound t) HG E). Qed.

Theorem infer_complete phi Gamma t B :
  has_ty phi Gamma t B -> exists A, infer phi Gamma t = Some A.
Proof.
  intros Ht; destruct (proj1 (proj2 checker_complete t) _ _ _ Ht) as (A & E & _); now exists A.
Qed.

Definition wf_ctx_dec phi Gamma : {wf_ctx phi Gamma} + {~ wf_ctx phi Gamma}.
Proof.
  destruct (check_ctx phi Gamma) eqn:E; [left | right]; rewrite <- check_ctx_spec;
    [exact E | congruence].
Defined. (* computes: a decider, run by reduction *)

Definition wf_ty_dec phi Gamma A :
  wf_ctx phi Gamma -> {wf_ty phi Gamma A} + {~ wf_ty phi Gamma A}.
Proof.
  intros HG; destruct (check_ty phi Gamma A) eqn:E; [left | right];
    rewrite <- (check_ty_spec _ _ _ HG); [exact E | congruence].
Defined. (* computes: a decider, run by reduction *)

Definition has_ty_dec phi Gamma t A :
  wf_ty phi Gamma A -> {has_ty phi Gamma t A} + {~ has_ty phi Gamma t A}.
Proof.
  intros HA; destruct (check phi Gamma t A) eqn:E; [left | right];
    rewrite <- (check_spec _ _ _ _ HA); [exact E | congruence].
Defined. (* computes: a decider, run by reduction *)

Definition typable_dec phi Gamma t :
  wf_ctx phi Gamma -> {exists A, has_ty phi Gamma t A} + {~ exists A, has_ty phi Gamma t A}.
Proof.
  intros HG; destruct (infer phi Gamma t) as [A |] eqn:E.
  - left; exists A; exact (proj1 (infer_sound _ _ _ _ HG E)).
  - right; intros (B & Ht); destruct (infer_complete _ _ _ _ Ht) as (A & E'); congruence.
Defined. (* computes: a decider, run by reduction *)

(** * Examples *)

(** On the boundary [x = 0 ∨ x = 1], a system of two reflexivity paths
    applied to [x] has an inferred type, [bool], glued from the types
    of its sides. *)
Example infer_split_boundary :
  infer [cor (ceq (dvar 0) d0) (ceq (dvar 0) d1)] []
    (papp (tsplit (ceq (dvar 0) d0) (plam ttrue) (ceq (dvar 0) d1) (plam ttrue)) (dvar 0))
  = Some TBool.
Proof. vm_compute; reflexivity. Qed.

(** [true] is not a path. *)
Example infer_papp_true : infer [] [] (papp ttrue d0) = None.
Proof. vm_compute; reflexivity. Qed.
