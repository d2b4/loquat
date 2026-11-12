(** C1a-Conj's faces along stages: a cofibration holds at a later stage
    when that stage satisfies its instance, and so at every later stage
    when it holds, so instances that hold at the same later stages have
    the same faces and are written alike by [ccanon], for C5's readback
    and reflection at a Glue type off its cofibration (CartesianTarget's
    NbeRbGlue.v and NbeReflectGlue.v).

    Source: Written here, following C1a's FacesCanon.v
    (CartesianInterval), its [decide_stage_sat], [faces_agree] and
    [ccanon_agree], and C1a's StageDecisions.v, its [decide_dcomp] and
    [decide_assoc], over the clauses of Faces.v. Departure: C1a's
    [faces_iff] compares faces by the stages where the cofibrations
    hold; here [faces_equiv] compares them by entailment, which
    [entails_complete] reaches from those stages. [ccanon_agree] already
    names the comparison by entailment here, so the comparisons along
    stages are [faces_stages] and [ccanon_stages].

    System: CartesianInterval_Conj. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Stages.
From Loquat.CartesianInterval_Conj Require Export Faces.
Import ListNotations.

Lemma sat_dvar_csubst tau a : sat dvar (csubst tau a) <-> sat tau a.
Proof. rewrite sat_csubst; apply sat_ext; intros n; apply dsubst_id. Qed.

(** A cofibration that holds at the identity stage holds everywhere. *)
Lemma sat_dvar_decide a : sat dvar a -> decide [] a = true.
Proof.
  intros H; apply decide_complete, entails_complete; intros sigma _.
  exact (sat_mono _ sigma _ H).
Qed.

(** A cofibration holds at a later stage when that stage satisfies its
    instance. *)
Lemma decide_stage_sat a sigma delta :
  decide [] (csubst (dcomp sigma delta) a) = true <-> sat sigma (csubst delta a).
Proof.
  rewrite sat_csubst; change (fun n => dsubst sigma (delta n)) with (dcomp sigma delta).
  rewrite <- sat_dvar_csubst; split; [| apply sat_dvar_decide].
  intros H; apply (entails_sound _ _ (decide_sound _ _ H)); intros c [].
Qed.

(** A cofibration that holds holds at every later stage. *)
Lemma decide_dcomp a tau delta :
  decide [] (csubst delta a) = true -> decide [] (csubst (dcomp tau delta) a) = true.
Proof. intros H; apply decide_stage_sat, (entails_sound _ _ (decide_sound _ _ H)); intros c []. Qed.

(** Deciding at a stage composed either way. *)
Lemma decide_assoc a sigma tau delta :
  decide [] (csubst (dcomp sigma (dcomp tau delta)) a) = decide [] (csubst (dcomp (dcomp sigma tau) delta) a).
Proof. f_equal; apply csubst_ext, seq_sym, dcomp_assoc. Qed.

(** Instances that hold at the same later stages entail each other. *)
Lemma entails_stages a a' delta delta' :
  (forall sigma, decide [] (csubst (dcomp sigma delta) a)
                 = decide [] (csubst (dcomp sigma delta') a')) ->
  entails [csubst delta a] (csubst delta' a').
Proof.
  intros H; apply entails_complete; intros sigma Hs.
  apply decide_stage_sat; rewrite <- H; apply decide_stage_sat, Hs; left; reflexivity.
Qed.

(** Instances that hold at the same later stages have the same faces. *)
Lemma faces_stages a a' delta delta' :
  (forall sigma, decide [] (csubst (dcomp sigma delta) a)
                 = decide [] (csubst (dcomp sigma delta') a')) ->
  faces (csubst delta a) = faces (csubst delta' a').
Proof.
  intros H; apply faces_equiv; apply entails_stages; [exact H |].
  intros sigma; symmetry; apply H.
Qed.

(** And they are written alike. *)
Lemma ccanon_stages a a' delta delta' :
  (forall sigma, decide [] (csubst (dcomp sigma delta) a)
                 = decide [] (csubst (dcomp sigma delta') a')) ->
  ccanon (csubst delta a) = ccanon (csubst delta' a').
Proof. intros H; unfold ccanon; f_equal; apply faces_stages, H. Qed.
