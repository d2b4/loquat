(** The cases of a composition at a stage, which mention no term: a
    stage reads its direction as trivial, or satisfies its cofibration,
    or does not; and the stage of a tube on a face, which satisfies the
    cofibration of a face where the face's unifier is applied first.
    The NbE models of C1c to C4 read a composition at [bool] through
    these.

    Source: Written here, for the readings of a composition at [bool] in
    the NbE models of C1c to C4, after C1b's VcomNatural.v
    (CartesianPaths); a face's unifier as in Faces.v, after Huber,
    Canonicity for Cubical Type Theory, arXiv 1607.04156v2, p. 23 (the
    observation before Remark 4.18). Moved from NbeComRead.v of C1c
    (CartesianPiSigma), C2 (CartesianGlue), C3 (CartesianCircle) and C4
    (CartesianUniverses), which stated them alike.

    System: CartesianInterval. Layer: algorithms.
    Dependencies: CartesianInterval.Faces, CartesianInterval.Stages,
    CartesianInterval.Semantics, CartesianInterval.InstanceLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Faces Stages Semantics.
From Loquat.CartesianInterval Require InstanceLaws.
Import ListNotations.

(** A stage reads the direction as trivial, or satisfies the
    cofibration, or does not. *)
Lemma stage_cases r r' a (D : stage) :
  dsubst D r = dsubst D r' \/
  (dsubst D r <> dsubst D r' /\ Semantics.sat D a) \/
  (dsubst D r <> dsubst D r' /\ ~ Semantics.sat D a).
Proof.
  destruct (dim_eqb (dsubst D r) (dsubst D r')) eqn:E; [left; apply dim_eqb_spec, E | right].
  assert (N : dsubst D r <> dsubst D r') by (intros H; apply dim_eqb_spec in H; congruence).
  destruct (decide [] (csubst D a)) eqn:Da;
    [left; split; [exact N | apply InstanceLaws.decide_csubst, Da] |].
  right; split; [exact N | intros H; apply InstanceLaws.decide_csubst in H; congruence].
Qed.

(** The stage of the tube on a face. *)
Definition face_stage (e : eqn) (sigma : stage) : stage :=
  dcomp (fun i => dup (face_mgu e) (S i)) sigma.

Lemma face_stage_sat a delta sigma e : In e (faces (csubst (dcomp sigma delta) a)) ->
  Semantics.sat (dcomp (face_stage e sigma) delta) a.
Proof.
  intros He; pose proof (face_mgu_sat_cof _ _ He) as H.
  apply sat_csubst in H; apply (sat_mono _ dshift) in H.
  refine (proj1 (sat_ext _ _ _ _) H); intros n; unfold face_stage, dcomp, dup; cbn [dscons].
  rewrite !dsubst_comp; reflexivity.
Qed.
