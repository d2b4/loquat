(** The cases of a composition at a stage in C5's completeness model,
    which mention no term: a cofibration is decided true without
    hypotheses after a stage exactly where the stage satisfies it, in
    C1a-Conj's semantics; a stage reads its direction as trivial, or
    satisfies its cofibration, or does not; and the stage of a tube at
    a consistent clause of the shifted canonical form of a cofibration
    stuck at a stage, which satisfies the cofibration where the
    clause's unifier is applied first. A stage that satisfies a stuck
    cofibration satisfies one of those clauses, after any dimension for
    the tube's, and factors through its unifier there. A part of C5's
    Norm (docs/plans/c5-norm.md).

    Source: Written here, following C1a's StageCases.v
    (CartesianInterval), whose header gives the sources, and its
    [faces_hit] (Faces.v). Departures: C5's tube at a clause [C] of
    [nf (cshift (ccanon a))] (NbeComStage.v) is read at the unifier
    [face_mgu C] itself, which also fixes the tube's dimension, where
    C4's was read at [dup (face_mgu e)] for a face [e] of [a]; only a
    consistent clause has a stage.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianTarget Require Import NbeSat NbeRbS1.
Import ListNotations.

(** * Decisions at a stage *)

Lemma decide_csat k a : decide [] (csubst k a) = true <-> Semantics.sat k a.
Proof.
  split; [intros D; apply entails_nil_sat, decide_sound, D |].
  intros S; apply decide_complete, sat_entails_nil, S.
Qed.

(** Cofibrations that hold at the same stages are decided alike. *)
Lemma decide_sat_iff a a' :
  (forall theta, Semantics.sat theta a <-> Semantics.sat theta a') -> decide [] a = decide [] a'.
Proof.
  intros H; apply Bool.eq_true_iff_eq; split; intros D; apply decide_complete, entails_complete;
    intros theta _; apply H + apply <- H;
    exact (Semantics.entails_sound _ _ (decide_sound _ _ D) theta (fun c (Hc : In c []) => match Hc with end)).
Qed.

(** A stage reads the direction as trivial, or satisfies the
    cofibration, or does not. *)
Lemma stage_cases r r' a (D : stage) :
  dsubst D r = dsubst D r' \/
  (dsubst D r <> dsubst D r' /\ Semantics.sat D a) \/
  (dsubst D r <> dsubst D r' /\ ~ Semantics.sat D a).
Proof.
  destruct (dim_eqb (dsubst D r) (dsubst D r')) eqn:E; [left; apply dim_eqb_spec, E | right].
  assert (N : dsubst D r <> dsubst D r') by (intros H; apply dim_eqb_spec in H; congruence).
  destruct (decide [] (csubst D a)) eqn:Da; [left; split; [exact N | apply decide_csat, Da] |].
  right; split; [exact N | intros H; apply decide_csat in H; congruence].
Qed.

(** * The stage of a tube at a clause *)

Definition face_stage (C : list eqn) (sigma : stage) : stage :=
  dcomp (fun i => face_mgu C (S i)) sigma.

Lemma face_stage_sat a delta sigma C :
  In C (nf (cshift (ccanon (csubst (dcomp sigma delta) a)))) -> clause_ok C = true ->
  Semantics.sat (dcomp (face_stage C sigma) delta) a.
Proof.
  intros HC Hok; pose proof (clause_tail_sat _ _ HC Hok) as H.
  apply Semantics.sat_csubst in H.
  refine (proj1 (Semantics.sat_ext _ _ _ _) H); intros n; unfold face_stage, dcomp.
  rewrite dsubst_comp; reflexivity.
Qed.

(** A stage that satisfies a cofibration not decided without
    hypotheses satisfies, after any dimension, a consistent clause of
    its shifted canonical form. *)
Lemma clauses_hit a s y : decide [] a = false -> Semantics.sat s a ->
  exists C, In C (nf (cshift (ccanon a))) /\ clause_ok C = true /\ sat_conj (dscons y s) C.
Proof.
  intros D H.
  assert (H1 : Semantics.sat (dscons y s) (cshift (ccanon a))).
  { unfold cshift; apply Semantics.sat_csubst.
    assert (H2 : Semantics.sat s (ccanon a))
      by (apply (Semantics.entails_sound _ _ (proj1 (ccanon_entails a D))); intros c [<- | []]; exact H).
    refine (proj1 (Semantics.sat_ext _ _ _ _) H2); intros n; reflexivity. }
  apply sat_nf in H1 as (C & HC & HsC); exists C; split; [exact HC |]; split; [| exact HsC].
  destruct (clause_ok C) eqn:Ok; [reflexivity |].
  discriminate (Semantics.entails_sound _ _ (clause_not_ok C Ok) (dscons y s)
                  (fun c Hc => match Hc with or_introl E => eq_ind _ _ (proj2 (sat_conj_iff _ _) HsC) _ E
                               | or_intror F => match F with end end)).
Qed.
