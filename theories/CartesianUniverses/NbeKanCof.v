(** The Kan predicate along the abstraction of a decoding in C4's
    completeness model moves along cofinally equivalent code
    environments ([ckan_at_abs_cof]), as the producers of the Kan
    clause at the decodings ([ukel], NbeKanClause.v) need at the
    cofinal closures of [clsame] (C4's Norm, part (n3d8h1d1a),
    docs/plans/c4-norm.md). The predicate's move to cofinally
    equivalent environments that it takes, [ckan_at_cof], is
    LibCubical's NbeKanMove.v's, given at this rung by
    NbeModelInstance.v, which also states the moves of [cper] and
    [cteq] that it reads.

    Source: Written here. The file's move of the predicate itself,
    written after LibCubical's NbeKanExt.v with the cofinal moves of
    NbeCofLevels.v's [teq_cof_lvl], went to LibCubical's NbeKanMove.v
    and this rung's NbeModelInstance.v. C3 (CartesianCircle) has no
    universes, and needs no such move.

    System: CartesianUniverses. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianUniverses Require Import NbeComEl.
From Loquat.CartesianUniverses Require Export NbeKanIcomPrem NbeLineInstance.
Import ListNotations.

(** * Along the abstraction of a decoding *)

(** The paths along the line of a family of terms, evaluated in
    environments each below the other, are each below the other, at a
    fuel that does not depend on the term. *)
Lemma cenv_le_tubes (f : nat -> tm) R R1 : cenv_mono R1 -> cenv_le R R1 ->
  cenv_le (fun j => cvtube (ceval (f j) R dvar)) (fun j => cvtube (ceval (f j) R1 dvar)).
Proof.
  intros M H m; destruct (H m) as (m' & H'); exists (Nat.max m m'); intros j.
  apply vle_vtube; intros sigma; apply eval_le; [lia |].
  apply (cenv_le_up R1 m'); [exact M | exact H' | lia].
Qed.

Lemma cenv_cof_abs_env u v P R R1 : creg u -> creg v -> cereg R -> cereg R1 -> cenv_cof R R1 ->
  cenv_cof (abs_env u v P R) (abs_env u v P R1).
Proof.
  intros Ru Rv G G1 [H H']; unfold abs_env.
  assert (T : forall R2, cereg R2 -> cereg (fun j => cvtube (ceval (nth j P abort) R2 dvar)))
    by (intros R2 G2 j; apply creg_cvtube, creg_eval, G2).
  apply cenv_cof_ccons; [exact Ru | exact Ru | | | apply ccof_refl |];
    [apply cereg_ccons; [exact Rv | apply T, G] | apply cereg_ccons; [exact Rv | apply T, G1] |].
  apply cenv_cof_ccons; [exact Rv | exact Rv | apply T, G | apply T, G1 | apply ccof_refl |].
  split; apply cenv_le_tubes; first [assumption | apply cereg_mono; assumption].
Qed.

(** The Kan predicate along the abstraction of a decoding moves along
    cofinally equivalent code environments. *)
Corollary ckan_at_abs_cof l A A' u v R R1 rho' : creg u -> creg v -> cereg R -> cereg R1 -> cereg rho' ->
  cenv_cof R R1 ->
  ckan_at l (ty_abs [] 2 A) A' (abs_env u v (ty_parts [] A) R) rho' dvar ->
  ckan_at l (ty_abs [] 2 A) A' (abs_env u v (ty_parts [] A) R1) rho' dvar.
Proof.
  intros Ru Rv G G1 G' E; apply ckan_at_cof; try assumption;
    [apply cereg_abs_env; assumption | apply cereg_abs_env; assumption
    | apply cenv_cof_abs_env; assumption | apply cenv_cof_refl].
Qed.
