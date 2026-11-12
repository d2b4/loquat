(** The faces of a cofibration of C1a-Conj that does not hold: the
    canonical clauses of its normal form that no other of them is
    entailed by. A clause is written by every oriented, proper equation
    it forces, sorted; the faces are sorted without repeats, and
    depend only on the cofibration up to interprovability ([faces_equiv]),
    so that readback writes a composition's or a Glue type's cofibration
    alike for those that entail each other.

    Source: Written here, following C1a's Faces.v and FacesCanon.v
    (CartesianInterval), where a face is one equation since C1a has no
    conjunction. A face is an irreducible cofibration below the given
    one, with its substitution, as in Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, p. 23 (the observation before Remark
    4.18): here a conjunction of equations, as for the identity types of
    Angiuli et al., MSCS 2021, §2.16, whose cofibrations C1a-Conj
    follows.

    System: CartesianInterval_Conj. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List Bool Sorted.
From Loquat.CartesianInterval Require Import Unify.
From Loquat.CartesianInterval Require StrictSort.
From Loquat.CartesianInterval_Conj Require Export Clauses ClauseOrder.
Import ListNotations.

(** * Faces *)

(** The canonical forms of the consistent clauses of a normal form. *)
Definition canon_clauses (a : cof) : list (list eqn) :=
  map clause_canon (filter clause_ok (nf a)).

(** No other clause of [Cs] lies strictly below [C]. *)
Definition maximalb (Cs : list (list eqn)) (C : list eqn) : bool :=
  forallb (fun D => negb (subsetb D C) || subsetb C D) Cs.

Definition faces (a : cof) : list (list eqn) :=
  if decide [] a then []
  else StrictSort.ssort clause_ltb (filter (maximalb (canon_clauses a)) (canon_clauses a)).

(** A cofibration written by its faces. *)
Definition ccanon (a : cof) : cof := dnf (faces a).

Lemma canon_clauses_below a C : In C (canon_clauses a) -> canonical C /\ entails [conj C] a.
Proof.
  intros H; apply in_map_iff in H as (D0 & <- & H); apply filter_In in H as [HD0 Hok].
  split; [now apply canonical_canon |].
  apply (entails1_trans _ _ _ (clause_canon_elim D0 Hok)).
  apply (proj2 (nf_equiv a _)), (in_dnf _ D0 _ HD0), E_hyp; now left.
Qed.

(** A consistent clause below a cofibration lies below a clause of its
    normal form. *)
Lemma entails_nf_clause C a :
  clause_ok C = true -> entails [conj C] a ->
  exists D, In D (nf a) /\ clause_ok D = true /\ entails [conj C] (conj D).
Proof.
  intros Hok Hent.
  assert (Ha : sat (face_mgu C) a).
  { apply (entails_sound _ _ Hent); intros c [<- | []]; now apply sat_conj_iff, face_mgu_sat. }
  apply sat_nf in Ha as (D & HD & Hs).
  assert (HCD : entails [conj C] (conj D)).
  { apply conj_intro; intros e He; apply forced_iff; [exact Hok |].
    apply dim_eqb_spec, (Hs e He). }
  exists D; repeat split; [exact HD | | exact HCD].
  destruct (clause_ok D) eqn:E; [reflexivity |].
  exfalso; apply (clause_ok_not_absurd C Hok), (entails1_trans _ _ _ HCD), clause_not_ok, E.
Qed.

Lemma clause_canon_in C a :
  clause_ok C = true -> In C (nf a) -> In (clause_canon C) (canon_clauses a).
Proof. intros Hok H; apply in_map, filter_In; auto. Qed.

(** The faces are the maximal canonical clauses below the cofibration. *)
Definition maximal (a : cof) (C : list eqn) : Prop :=
  canonical C /\ entails [conj C] a /\
  forall D, canonical D -> entails [conj D] a -> incl D C -> D = C.

Theorem faces_spec a C : decide [] a = false -> In C (faces a) <-> maximal a C.
Proof.
  intros Hd; unfold faces; rewrite Hd.
  rewrite (StrictSort.ssort_in clause_lt clause_ltb clause_ltb_spec clause_lt_total), filter_In.
  split.
  - intros [HC Hm]; destruct (canon_clauses_below a C HC) as [Hcan Hent].
    split; [exact Hcan | split; [exact Hent |]].
    intros D HD HDa Hle.
    destruct (entails_nf_clause D a (proj1 HD) HDa) as (D1 & HD1 & Hok1 & HDD1).
    pose proof (canon_incl D D1 HD Hok1 HDD1) as Hle1.
    pose proof (clause_canon_in D1 a Hok1 HD1) as Hin1.
    apply (proj1 (forallb_forall _ _) Hm) in Hin1.
    apply orb_true_iff in Hin1 as [Hin1 | Hin1].
    + apply negb_true_iff in Hin1.
      assert (subsetb (clause_canon D1) C = true) by
        (apply subsetb_spec; intros e He; now apply Hle, Hle1).
      congruence.
    + apply subsetb_spec in Hin1.
      apply (canonical_antisym _ _ HD Hcan Hle); intros e He; now apply Hle1, Hin1.
  - intros (Hcan & Hent & Hmax).
    destruct (entails_nf_clause C a (proj1 Hcan) Hent) as (D0 & HD0 & Hok0 & HCD).
    assert (HC0 : clause_canon D0 = C).
    { apply Hmax; [now apply canonical_canon | | now apply (canon_incl C D0)].
      now apply (canon_clauses_below a), clause_canon_in. }
    split; [rewrite <- HC0; now apply clause_canon_in |].
    apply forallb_forall; intros D HD.
    destruct (canon_clauses_below a D HD) as [HDc HDa].
    destruct (subsetb D C) eqn:E; simpl; [| reflexivity].
    apply subsetb_spec, (Hmax D HDc HDa) in E; subst D.
    apply subsetb_spec, incl_refl.
Qed.

Lemma faces_sorted a : StronglySorted clause_lt (faces a).
Proof.
  unfold faces; destruct (decide [] a); [constructor |].
  exact (StrictSort.ssort_sorted clause_lt clause_ltb clause_ltb_spec clause_lt_trans
           clause_lt_total _).
Qed.

Lemma decide_equiv a b : entails [a] b -> entails [b] a -> decide [] a = decide [] b.
Proof.
  intros Hab Hba; destruct (decide [] a) eqn:Ea, (decide [] b) eqn:Eb; try reflexivity.
  - rewrite (decide_complete [] b (entails_cut _ _ _ (decide_sound _ _ Ea) Hab)) in Eb; discriminate.
  - rewrite (decide_complete [] a (entails_cut _ _ _ (decide_sound _ _ Eb) Hba)) in Ea; discriminate.
Qed.

Lemma maximal_equiv a b C : entails [a] b -> entails [b] a -> maximal a C -> maximal b C.
Proof.
  intros Hab Hba (Hc & He & Hm); split; [exact Hc | split].
  - eapply entails1_trans; eassumption.
  - intros D HD Hle Hinc; apply (Hm D HD); [eapply entails1_trans; eassumption | exact Hinc].
Qed.

(** Cofibrations that entail each other have the same faces. *)
Theorem faces_equiv a b : entails [a] b -> entails [b] a -> faces a = faces b.
Proof.
  intros Hab Hba; destruct (decide [] a) eqn:Ea.
  - assert (Eb : decide [] b = true) by now rewrite <- (decide_equiv a b).
    unfold faces; now rewrite Ea, Eb.
  - assert (Eb : decide [] b = false) by now rewrite <- (decide_equiv a b).
    apply (StrictSort.ssorted_unique clause_lt clause_lt_irrefl clause_lt_trans);
      [apply faces_sorted | apply faces_sorted |].
    intros C; rewrite (faces_spec a C Ea), (faces_spec b C Eb).
    split; apply maximal_equiv; assumption.
Qed.

Corollary ccanon_agree a b : entails [a] b -> entails [b] a -> ccanon a = ccanon b.
Proof. intros Hab Hba; unfold ccanon; now rewrite (faces_equiv a b). Qed.

Lemma faces_canonical a C : In C (faces a) -> canonical C.
Proof.
  unfold faces; destruct (decide [] a) eqn:E; [intros [] |].
  rewrite (StrictSort.ssort_in clause_lt clause_ltb clause_ltb_spec clause_lt_total), filter_In.
  intros [H _]; exact (proj1 (canon_clauses_below a C H)).
Qed.

Theorem faces_sound a C : In C (faces a) -> entails [conj C] a.
Proof.
  unfold faces; destruct (decide [] a) eqn:E; [intros [] |].
  rewrite (StrictSort.ssort_in clause_lt clause_ltb clause_ltb_spec clause_lt_total), filter_In.
  intros [H _]; exact (proj2 (canon_clauses_below a C H)).
Qed.

Theorem faces_cover a : decide [] a = false -> entails [a] (dnf (faces a)).
Proof.
  intros Hd; apply entails_complete; intros sigma Hs.
  assert (Ha : sat sigma a) by (apply Hs; now left).
  apply sat_nf in Ha as (D0 & HD0 & HD0s).
  assert (Hok : clause_ok D0 = true).
  { destruct (clause_ok D0) eqn:E; [reflexivity |].
    pose proof (entails_sound _ _ (clause_not_ok D0 E) sigma) as H; simpl in H.
    enough (d0 = d1) by discriminate.
    apply H; intros c [<- | []]; now apply sat_conj_iff. }
  assert (Hin : In (clause_canon D0) (canon_clauses a)) by now apply clause_canon_in.
  set (L := filter (fun D => subsetb D (clause_canon D0)) (canon_clauses a)).
  assert (HL : L <> []).
  { intros E; assert (HIn : In (clause_canon D0) L); [| rewrite E in HIn; destruct HIn].
    apply filter_In; split; [exact Hin | apply subsetb_spec, incl_refl]. }
  destruct (minimal_exists L HL) as (M & HM & Hmin).
  apply filter_In in HM as [HMin HMsub]; apply subsetb_spec in HMsub.
  assert (HMf : In M (faces a)).
  { unfold faces; rewrite Hd.
    rewrite (StrictSort.ssort_in clause_lt clause_ltb clause_ltb_spec clause_lt_total), filter_In.
    split; [exact HMin |].
    apply forallb_forall; intros D HD.
    destruct (subsetb D M) eqn:E; simpl; [| reflexivity].
    apply subsetb_spec in E; apply subsetb_spec, Hmin; [| exact E].
    apply filter_In; split; [exact HD |].
    apply subsetb_spec; intros e He; now apply HMsub, E. }
  assert (HsM : sat sigma (conj M)).
  { apply sat_conj_iff; intros e He.
    assert (Hc : In e (clause_canon D0)) by now apply HMsub.
    apply clause_canon_spec in Hc as (_ & _ & Hent); [| exact Hok].
    apply (entails_sound _ _ Hent); intros c [<- | []]; now apply sat_conj_iff. }
  apply (entails_sound _ _ (in_dnf [conj M] M (faces a) HMf (E_hyp [conj M] (conj M) (or_introl eq_refl)))).
  intros c [<- | []]; exact HsM.
Qed.

(** The canonical form entails the cofibration, consistent or not. *)
Lemma ccanon_entails_r a : entails [ccanon a] a.
Proof.
  apply (dnf_elim _ (faces a)); [apply E_hyp; now left |].
  intros C HC; apply (entails_weaken _ _ (faces_sound a C HC)).
  intros c [<- | []]; now left.
Qed.

Lemma ccanon_entails a : decide [] a = false -> entails [a] (ccanon a) /\ entails [ccanon a] a.
Proof. intros Hd; split; [now apply faces_cover | apply ccanon_entails_r]. Qed.

Lemma face_mgu_sat_cof a C : In C (faces a) -> sat (face_mgu C) a.
Proof.
  intros H; apply (entails_sound _ _ (faces_sound a C H)); intros c [<- | []].
  now apply sat_conj_iff, face_mgu_sat, (faces_canonical a C).
Qed.

(** * Examples *)

Example faces_order :
  faces (cand (ceq (dvar 1) d0) (ceq (dvar 0) d1))
  = faces (cand (ceq (dvar 0) d1) (ceq (dvar 1) d0)).
Proof. reflexivity. Qed.

Example faces_forces :
  faces (cand (ceq (dvar 0) (dvar 1)) (ceq (dvar 1) d1)) =
  [[(dvar 0, d1); (dvar 1, d1); (dvar 1, dvar 0)]].
Proof. reflexivity. Qed.

(** A clause below another is dropped, and [0 = 1] with it. *)
Example faces_maximal :
  faces (cor (ceq (dvar 0) d0) (cor (cand (ceq (dvar 0) d0) (ceq (dvar 1) d1)) cbot))
  = [[(dvar 0, d0)]].
Proof. reflexivity. Qed.
