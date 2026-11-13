(** The cases of a composition at a stage in C5's completeness model,
    which mention no term: a cofibration is decided true without
    hypotheses after a stage exactly where the stage satisfies it, in
    C1a-Conj's semantics; a stage reads its direction as trivial, or
    satisfies its cofibration, or does not; and the stage of a tube at
    a consistent clause of the shifted canonical form of a cofibration
    stuck at a stage, which satisfies the cofibration where the
    clause's unifier is applied first. A stage that satisfies a stuck
    cofibration satisfies one of those clauses, after any dimension for
    the tube's, and factors through its unifier there. Cofibrations
    that hold at the same stages, or are equivalent under hypotheses a
    stage satisfies, are decided alike there; [∀ c] at a stage gives
    [c] at each point after it; and satisfaction moves along later and
    shifted stages. A part of C5's Norm (docs/plans/c5-norm.md).

    Source: Written here, following C1a's StageCases.v
    (CartesianInterval), whose header gives the sources, and its
    [faces_hit] (Faces.v); the laws of [∀] and along stages follow
    C1a's StageDecisions.v, InstanceLaws.v and Semantics.v, here in
    C1a-Conj's semantics. Departures: C5's tube at a clause [C] of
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

(** Cofibrations equivalent under hypotheses are decided alike at a
    stage that satisfies them. *)
Lemma decide_entails_iff phi a a' delta : csat delta phi ->
  entails (a :: phi) a' -> entails (a' :: phi) a ->
  decide [] (csubst delta a) = decide [] (csubst delta a').
Proof.
  intros Hs H H'; apply Bool.eq_true_iff_eq; rewrite !decide_csat; split; intros S.
  - exact (csat_entails _ _ _ (csat_cons _ _ _ Hs S) H).
  - exact (csat_entails _ _ _ (csat_cons _ _ _ Hs S) H').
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

(** * A cofibration under [∀] *)

(** Where [∀ c] holds at a stage, [c] holds at the stage consed with
    any dimension, after any later stage. *)
Lemma decide_call_at c delta sigma x : decide [] (csubst delta (call c)) = true ->
  decide [] (csubst (dscons x (dcomp sigma delta)) c) = true.
Proof.
  intros H; apply decide_csat in H; apply decide_csat; cbn [Semantics.sat] in H.
  apply (Semantics.sat_mono _ (dscons x sigma)) in H.
  refine (proj1 (Semantics.sat_ext _ _ _ _) H); intros [| n]; [reflexivity |].
  cbn; rewrite dsubst_comp; reflexivity.
Qed.

(** [∀ c] is decided at a stage as [c] at the stage's generic point. *)
Lemma decide_call_generic c delta :
  decide [] (csubst delta (call c)) = decide [] (csubst (dscons (dvar 0) (dcomp dshift delta)) c).
Proof.
  apply Bool.eq_true_iff_eq; rewrite !decide_csat; cbn [Semantics.sat].
  apply Semantics.sat_ext; intros [| n]; reflexivity.
Qed.

Lemma decide_call_point c delta x : decide [] (csubst delta (call c)) = true ->
  decide [] (csubst (dscons x delta) c) = true.
Proof.
  intros H; apply decide_csat in H; apply decide_csat; cbn [Semantics.sat] in H.
  apply (Semantics.sat_mono _ (dscons x dvar)) in H.
  refine (proj1 (Semantics.sat_ext _ _ _ _) H); intros [| n]; [reflexivity |].
  cbn; rewrite dsubst_comp; apply dsubst_id.
Qed.

(** A cofibration that holds at a stage holds at every later one. *)
Lemma sat_later s D c : Semantics.sat D c -> Semantics.sat (dcomp s D) c.
Proof. intros H; exact (Semantics.sat_mono _ s _ H). Qed.

(** * Satisfaction along stages *)

Lemma sat_csubst_dcomp a delta sigma s :
  Semantics.sat s (csubst (dcomp sigma delta) a) <-> Semantics.sat (dcomp (dcomp s sigma) delta) a.
Proof.
  rewrite Semantics.sat_csubst; apply Semantics.sat_ext; intros n; symmetry; apply dsubst_dcomp.
Qed.

Lemma sat_cshift sigma a : Semantics.sat sigma (cshift a) <-> Semantics.sat (fun n => sigma (S n)) a.
Proof. unfold cshift; rewrite Semantics.sat_csubst; apply Semantics.sat_ext; intros n; reflexivity. Qed.

(** A cofibration shifted past a dimension holds at a stage extended
    by it exactly where it holds at the stage. *)
Lemma sat_line_stage sigma tau y D c :
  Semantics.sat (dcomp sigma (dscons y (dcomp tau D))) (cshift c) <->
  Semantics.sat (dcomp (dcomp sigma tau) D) c.
Proof.
  unfold cshift; rewrite Semantics.sat_csubst; apply Semantics.sat_ext; intros n; unfold dcomp; cbn.
  apply dsubst_comp.
Qed.
