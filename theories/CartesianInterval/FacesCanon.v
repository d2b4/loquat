(** The faces as a canonical form of a cofibration. Cofibrations that
    entail each other have the same faces, so cofibrations true at the
    same stages do, and so do instances that hold at the same later
    stages (stated first in C2's NbeGlueGlue.v, CartesianGlue, for
    readback at a Glue type). A cofibration written by its faces,
    [ccanon], is then written alike for cofibrations that entail each
    other (stated first in C2's Domain.v, for the [unglue] off a Glue
    type's cofibration), and one that does not hold entails its
    canonical form and is entailed by it (stated first in C2's
    GluingReflectionLaws.v), so two that do not hold and share a
    canonical form entail each other (stated first in C4's
    InjectivityGlue.v).

    Source: Written here, for C1b's normalization function
    (CartesianPaths' Evaluation.v), which reads the tube of a stuck
    composition at each face. The faces are canonical because the
    unifier of one face makes another hold only when the two are the
    same equation up to orientation (Faces.v's [face_mgu_unique]).

    System: CartesianInterval. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Bool PeanoNat Lia Sorted.
From Loquat.CartesianInterval Require Export Faces.
From Loquat.CartesianInterval Require Import Stages.
Import ListNotations.

(** * Canonicity *)

Lemma faces_incl a b e :
  decide [] b = false -> entails [a] b -> In e (faces a) -> In e (faces b).
Proof.
  intros Hb Hab He.
  assert (Ha : decide [] a = false).
  { destruct (decide [] a) eqn:E; [| reflexivity].
    unfold faces in He; rewrite E in He; destruct He. }
  pose proof (face_mgu_sat_cof _ _ He) as Hs.
  pose proof (entails_sound _ _ Hab _ ltac:(intros c [<- | []]; exact Hs)) as Hb'.
  apply sat_nf in Hb' as (e1 & H1 & Hs1).
  assert (Hne : fst e1 <> snd e1).
  { intros E; enough (decide [] b = true) by congruence; apply sat_dvar_decide, sat_nf.
    exists e1; split; [exact H1 |]; unfold eqc; now rewrite E. }
  assert (Hp : proper e1 = true).
  { unfold proper; apply andb_true_iff; split; apply negb_true_iff.
    - destruct (dim_eqb _ _) eqn:E; [apply dim_eqb_spec in E; contradiction | reflexivity].
    - destruct e1 as [[| |] [| |]]; try reflexivity; unfold eqc in Hs1; discriminate. }
  pose proof (faces_proper _ _ He) as Hpe.
  pose proof (face_mgu_unique e e1 Hpe Hne Hs1) as Ee1.
  apply (faces_in _ _ Ha) in He as (e0 & _ & _ & ->).
  rewrite orient_idem in Ee1; rewrite <- Ee1.
  apply (faces_in _ _ Hb); exists e1; auto.
Qed.

Theorem faces_equiv a b : entails [a] b -> entails [b] a -> faces a = faces b.
Proof.
  intros Hab Hba.
  destruct (decide [] a) eqn:Ha, (decide [] b) eqn:Hb.
  - unfold faces; now rewrite Ha, Hb.
  - exfalso; enough (decide [] b = true) by congruence.
    apply decide_sound in Ha; apply decide_complete.
    exact (entails_cut _ _ _ Ha Hab).
  - exfalso; enough (decide [] a = true) by congruence.
    apply decide_sound in Hb; apply decide_complete.
    exact (entails_cut _ _ _ Hb Hba).
  - apply sorted_unique; [unfold faces; rewrite Ha; apply sort_sorted |
      unfold faces; rewrite Hb; apply sort_sorted |].
    intros e; split; [apply (faces_incl a) | apply (faces_incl b)]; assumption.
Qed.

(** Cofibrations true at the same stages have the same faces. *)
Lemma faces_iff a a' :
  (forall rho, Semantics.sat rho a <-> Semantics.sat rho a') -> faces a = faces a'.
Proof.
  intros H; apply faces_equiv; apply entails_complete; intros rho Hr;
    apply H, Hr; left; reflexivity.
Qed.

(** * Faces and later stages *)

Lemma sat_dvar_csubst tau a : sat dvar (csubst tau a) <-> sat tau a.
Proof. rewrite sat_csubst; apply sat_ext; intros n; apply dsubst_id. Qed.

(** A cofibration holds at a later stage when that stage satisfies its
    instance. *)
Lemma decide_stage_sat a sigma delta :
  decide [] (csubst (dcomp sigma delta) a) = true <-> sat sigma (csubst delta a).
Proof.
  rewrite sat_csubst; change (fun n => dsubst sigma (delta n)) with (dcomp sigma delta).
  rewrite <- sat_dvar_csubst; split; [| apply sat_dvar_decide].
  intros H; apply (entails_sound _ _ (decide_sound _ _ H)); intros c [].
Qed.

(** Cofibrations that hold at the same later stages have the same
    faces. *)
Lemma faces_agree a a' delta delta' :
  (forall sigma, decide [] (csubst (dcomp sigma delta) a)
                 = decide [] (csubst (dcomp sigma delta') a')) ->
  faces (csubst delta a) = faces (csubst delta' a').
Proof.
  intros H; apply faces_iff; intros sigma; rewrite <- !decide_stage_sat, H; reflexivity.
Qed.

(** * The canonical form *)

(** A cofibration written by its faces: cofibrations that entail each
    other are written alike ([faces_equiv]). *)
Definition ccanon (a : cof) : cof := disj (faces a).

(** Cofibrations that hold at the same later stages are written alike. *)
Lemma ccanon_agree a a' delta delta' :
  (forall sigma, decide [] (csubst (dcomp sigma delta) a)
                 = decide [] (csubst (dcomp sigma delta') a')) ->
  ccanon (csubst delta a) = ccanon (csubst delta' a').
Proof. intros H; unfold ccanon; f_equal; apply faces_agree, H. Qed.

(** Cofibrations that entail each other are decided alike. *)
Lemma decide_agree c x : entails [c] x -> entails [x] c -> decide [] c = decide [] x.
Proof.
  intros H1 H2; destruct (decide [] c) eqn:Hc, (decide [] x) eqn:Hx; try reflexivity; exfalso.
  - rewrite (decide_complete _ _ (entails_cut _ _ _ (decide_sound _ _ Hc) H1)) in Hx; discriminate.
  - rewrite (decide_complete _ _ (entails_cut _ _ _ (decide_sound _ _ Hx) H2)) in Hc; discriminate.
Qed.

(** A cofibration entailing one that does not hold, and entailed by
    it, entails its canonical form and is entailed by it. *)
Lemma ccanon_entails c x : entails [c] x -> entails [x] c -> decide [] x = false ->
  entails [c] (ccanon x) /\ entails [ccanon x] c.
Proof.
  intros Hcx Hxc Hx; split.
  - apply (entails_cut _ _ _ Hcx); apply (entails_weaken _ _ (faces_cover _ Hx)).
    intros y [<- | []]; now left.
  - apply (entails_cut _ x).
    + apply (disj_elim _ _ _ (entails_head _ _)); intros e He.
      apply (entails_weaken _ _ (faces_sound _ _ He)); intros y [<- | []]; now left.
    + apply (entails_weaken _ _ Hxc); intros y [<- | []]; now left.
Qed.

(** Cofibrations that do not hold, with one canonical form, are
    equivalent, a converse of [faces_equiv] where they do not hold. *)
Lemma ccanon_cut c c' : decide [] c = false -> decide [] c' = false -> ccanon c = ccanon c' -> entails [c] c'.
Proof.
  intros Hc Hc' E; pose proof (proj1 (ccanon_entails _ _ (entails_head _ _) (entails_head _ _) Hc)) as H1.
  pose proof (proj2 (ccanon_entails _ _ (entails_head _ _) (entails_head _ _) Hc')) as H2.
  rewrite E in H1; apply (entails_cut _ _ _ H1); apply (entails_weaken _ _ H2).
  intros y [<- | []]; now left.
Qed.
