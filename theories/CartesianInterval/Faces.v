(** The faces of a cofibration that does not hold: the equations of its
    normal form, each oriented, without trivial or absurd ones, sorted
    without repeats. Each face entails the cofibration, the faces cover
    it, and cofibrations that entail each other have the same faces, so
    the faces are a canonical form of a cofibration up to entailment, or
    up to the stages that satisfy it. A stage that satisfies the
    cofibration satisfies one of its faces, and factors through that
    face's unifier. A cofibration's instance at a stage holds at a
    later stage when that stage satisfies it, so instances that hold at
    the same later stages have the same faces (stated first in C2's
    NbeGlueGlue.v, CartesianGlue, for readback at a Glue type).

    Source: Written here, for C1b's normalization function
    (CartesianPaths' Evaluation.v), which reads the tube of a stuck
    composition at each face. A face is an irreducible cofibration
    below the given one, with its substitution, as in Huber, Canonicity
    for Cubical Type Theory, arXiv 1607.04156v2, p. 23 (the observation
    before Remark 4.18); C1a has no conjunction, so a face is one
    equation (Normal.v). The faces are canonical because the unifier
    of one face makes another hold only when the two are the same
    equation up to orientation.

    System: CartesianInterval. Layer: algorithms.
    Dependencies: CartesianInterval.Decision, CartesianInterval.EqnSort,
    CartesianInterval.Stages, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Bool PeanoNat Lia Sorted.
From Loquat.CartesianInterval Require Export Decision EqnSort.
From Loquat.CartesianInterval Require Import Stages.
Import ListNotations.

(** * Faces *)

(** The larger side first. *)
Definition orient (e : eqn) : eqn :=
  if dcode (fst e) <? dcode (snd e) then (snd e, fst e) else e.

Definition absurdb (e : eqn) : bool :=
  match e with (d0, d1) | (d1, d0) => true | _ => false end.

(** Neither trivial nor absurd. *)
Definition proper (e : eqn) : bool := negb (dim_eqb (fst e) (snd e)) && negb (absurdb e).

Definition faces (a : cof) : list eqn :=
  if decide [] a then [] else sort (map orient (filter proper (nf a))).

(** The most general unifier of an equation. *)
Definition face_mgu (e : eqn) : nat -> dim :=
  match solve dvar [e] with Some theta => theta | None => dvar end.

(** A test of every element of a list, such as the faces, depends only
    on its values there. *)
Lemma forallb_in_ext {A} (f g : A -> bool) l :
  (forall x, In x l -> f x = g x) -> forallb f l = forallb g l.
Proof.
  induction l as [| x l IH]; simpl; intros H; [reflexivity |].
  rewrite (H x (or_introl eq_refl)), IH; auto.
Qed.

Lemma orient_sat sigma e : sat sigma (eqc (orient e)) <-> sat sigma (eqc e).
Proof.
  unfold orient; destruct (_ <? _); unfold eqc; simpl; [split; intros; congruence | tauto].
Qed.

Lemma orient_proper e : proper (orient e) = proper e.
Proof.
  destruct e as [r s]; unfold orient; simpl; destruct (_ <? _); [| reflexivity].
  unfold proper; simpl; f_equal.
  - destruct r, s; simpl; try reflexivity; rewrite Nat.eqb_sym; reflexivity.
  - destruct r, s; reflexivity.
Qed.

Lemma orient_swap r s : r <> s -> orient (r, s) = orient (s, r).
Proof.
  intros H; unfold orient; simpl.
  destruct (Nat.ltb_spec (dcode r) (dcode s)), (Nat.ltb_spec (dcode s) (dcode r));
    try reflexivity; try lia.
  destruct H; apply dcode_inj; lia.
Qed.

Lemma orient_idem e : orient (orient e) = orient e.
Proof.
  destruct e as [r s]; unfold orient; simpl.
  destruct (Nat.ltb_spec (dcode r) (dcode s)); simpl.
  - destruct (Nat.ltb_spec (dcode s) (dcode r)); [lia | reflexivity].
  - destruct (Nat.ltb_spec (dcode r) (dcode s)); [lia | reflexivity].
Qed.

Lemma faces_in a e :
  decide [] a = false ->
  In e (faces a) <-> exists e0, In e0 (nf a) /\ proper e0 = true /\ e = orient e0.
Proof.
  intros Ha; unfold faces; rewrite Ha, sort_in, in_map_iff.
  split; [intros (e0 & <- & H) | intros (e0 & H1 & H2 & ->)].
  - apply filter_In in H; exists e0; tauto.
  - exists e0; split; [reflexivity |]; apply filter_In; tauto.
Qed.

Lemma faces_proper a e : In e (faces a) -> proper e = true.
Proof.
  destruct (decide [] a) eqn:Ha; [unfold faces; rewrite Ha; intros [] |].
  intros H; apply (faces_in _ _ Ha) in H as (e0 & _ & H & ->).
  now rewrite orient_proper.
Qed.

(** A cofibration that its generic point satisfies holds. *)
Lemma sat_dvar_decide a : sat dvar a -> decide [] a = true.
Proof.
  intros H; apply decide_complete, entails_complete; intros sigma _.
  exact (sat_mono _ sigma _ H).
Qed.

(** * The unifier of a face *)

Lemma face_mgu_dassign e :
  proper e = true ->
  exists n w, w <> dvar n /\ (e = (dvar n, w) \/ e = (w, dvar n)) /\
    forall k, face_mgu e k = dassign n w k.
Proof.
  destruct e as [r s]; unfold proper, face_mgu; simpl; intros H.
  apply andb_true_iff in H as [H1 H2]; apply negb_true_iff in H1, H2.
  destruct r as [| | n], s as [| | m]; simpl in H1, H2 |- *; try discriminate.
  - exists m, d0; split; [discriminate | split; [now right | reflexivity]].
  - exists m, d1; split; [discriminate | split; [now right | reflexivity]].
  - exists n, d0; split; [discriminate | split; [now left | reflexivity]].
  - exists n, d1; split; [discriminate | split; [now left | reflexivity]].
  - rewrite H1; exists n, (dvar m); split; [| split; [now left | reflexivity]].
    intros E; injection E as ->; now rewrite Nat.eqb_refl in H1.
Qed.

Lemma face_mgu_sat e : proper e = true -> sat (face_mgu e) (eqc e).
Proof.
  intros H; destruct (face_mgu_dassign e H) as (n & w & Hw & He & Hu).
  assert (Hww : dsubst (dassign n w) w = w).
  { destruct w as [| | m]; simpl; [reflexivity | reflexivity |]; unfold dassign.
    destruct (Nat.eqb_spec m n); [subst; contradiction | reflexivity]. }
  assert (Hn : dsubst (dassign n w) (dvar n) = w)
    by (cbn; unfold dassign; now rewrite Nat.eqb_refl).
  destruct He as [-> | ->]; unfold eqc; cbn [sat fst snd];
    rewrite !(dsubst_ext _ _ _ Hu), Hn, Hww; reflexivity.
Qed.

(** The unifier of a proper equation makes another one hold only when
    the two are the same up to orientation. *)
Lemma face_mgu_unique e e' :
  proper e = true -> fst e' <> snd e' -> sat (face_mgu e) (eqc e') ->
  orient e' = orient e.
Proof.
  intros He Hne' Hs; destruct (face_mgu_dassign e He) as (n & w & Hw & Ee & Hu).
  unfold eqc in Hs; simpl in Hs; rewrite !(dsubst_ext _ _ _ Hu) in Hs.
  assert (Hfix : forall p, p <> dvar n -> dsubst (dassign n w) p = p).
  { intros [| | m] Hp; simpl; [reflexivity | reflexivity |]; unfold dassign.
    destruct (Nat.eqb_spec m n); [subst; contradiction | reflexivity]. }
  assert (Hn : dsubst (dassign n w) (dvar n) = w)
    by (simpl; unfold dassign; now rewrite Nat.eqb_refl).
  assert (Ew : orient (dvar n, w) = orient (w, dvar n)) by (apply orient_swap; auto).
  destruct e' as [p q]; cbn [fst snd] in *.
  assert (Hd : forall x, x = dvar n \/ x <> dvar n).
  { intros x; destruct (dim_eqb x (dvar n)) eqn:E; [left; now apply dim_eqb_spec |].
    right; intros E'; apply dim_eqb_spec in E'; congruence. }
  destruct (Hd p) as [Ep | Ep], (Hd q) as [Eq | Eq].
  - congruence.
  - subst p; rewrite Hn, (Hfix q Eq) in Hs; subst q.
    destruct Ee as [-> | ->]; [reflexivity | exact Ew].
  - subst q; rewrite Hn, (Hfix p Ep) in Hs; subst p.
    destruct Ee as [-> | ->]; [symmetry; exact Ew | reflexivity].
  - rewrite (Hfix p Ep), (Hfix q Eq) in Hs; contradiction.
Qed.

(** * Faces entail and cover the cofibration *)

Lemma sat_disj sigma es : sat sigma (disj es) <-> exists e, In e es /\ sat sigma (eqc e).
Proof.
  induction es as [| e es IH]; simpl.
  - split; [discriminate | intros (? & [] & _)].
  - rewrite IH; split.
    + intros [H | (e' & H1 & H2)]; [exists e | exists e']; auto.
    + intros (e' & [<- | H1] & H2); [now left | right; eauto].
Qed.

Theorem faces_sound a e : In e (faces a) -> entails [eqc e] a.
Proof.
  destruct (decide [] a) eqn:Ha; [unfold faces; rewrite Ha; intros [] |].
  intros H; apply (faces_in _ _ Ha) in H as (e0 & H0 & _ & ->).
  apply entails_complete; intros sigma Hs.
  specialize (Hs _ (or_introl eq_refl)); apply (proj1 (orient_sat _ _)) in Hs.
  apply sat_nf; exists e0; auto.
Qed.

Theorem faces_cover a : decide [] a = false -> entails [a] (disj (faces a)).
Proof.
  intros Ha; apply entails_complete; intros sigma Hs.
  specialize (Hs _ (or_introl eq_refl)); apply sat_nf in Hs as (e0 & H0 & Hs).
  apply sat_disj; exists (orient e0); split; [| now apply orient_sat].
  apply (faces_in _ _ Ha); exists e0; split; [exact H0 | split; [| reflexivity]].
  unfold proper; apply andb_true_iff; split; apply negb_true_iff.
  - destruct (dim_eqb _ _) eqn:E; [| reflexivity].
    apply dim_eqb_spec in E; exfalso.
    enough (decide [] a = true) by congruence; apply sat_dvar_decide, sat_nf.
    exists e0; split; [exact H0 |]; unfold eqc; now rewrite E.
  - destruct e0 as [[| |] [| |]]; try reflexivity; discriminate.
Qed.

Corollary face_mgu_sat_cof a e : In e (faces a) -> sat (face_mgu e) a.
Proof.
  intros H; apply (entails_sound _ _ (faces_sound _ _ H)).
  intros c [<- | []]; apply face_mgu_sat, (faces_proper _ _ H).
Qed.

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

(** A stage that satisfies a proper equation factors through its
    unifier. *)
Lemma face_mgu_factor e tau :
  proper e = true -> sat tau (eqc e) ->
  forall n, dsubst tau (face_mgu e n) = tau n.
Proof.
  intros He Hs n. destruct (face_mgu_dassign e He) as (m & w & _ & Ee & Hu).
  rewrite Hu; unfold dassign. destruct (Nat.eqb_spec n m) as [-> | _]; [| reflexivity].
  destruct Ee as [-> | ->]; unfold eqc in Hs; simpl in Hs; congruence.
Qed.

(** A stage that satisfies a cofibration that does not hold
    satisfies one of its faces. *)
Lemma faces_hit a tau :
  decide [] a = false -> sat tau a ->
  exists e, In e (faces a) /\ sat tau (eqc e).
Proof.
  intros Ha Hs. apply sat_disj.
  apply (entails_sound _ _ (faces_cover a Ha)); intros c [<- | []]; exact Hs.
Qed.

(** * Examples *)

(** The faces of [x = 0 ∨ (0 = x ∨ 0 = 1)], for [x] index 0. *)
Example faces_repeat :
  faces (cor (ceq (dvar 0) d0) (cor (ceq d0 (dvar 0)) cbot)) = [(dvar 0, d0)].
Proof. reflexivity. Qed.

(** The two cofibrations [y = x ∨ x = 1] and [x = 1 ∨ x = y] have the
    same faces. *)
Example faces_order :
  faces (cor (ceq (dvar 1) (dvar 0)) (ceq (dvar 0) d1))
  = faces (cor (ceq (dvar 0) d1) (ceq (dvar 0) (dvar 1))).
Proof. reflexivity. Qed.
