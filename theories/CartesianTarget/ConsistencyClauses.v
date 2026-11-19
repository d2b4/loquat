(** Clauses below a bound, for C5's consistency (part (c3a) of
    docs/plans/c5-cons.md): a cofibration below [k]
    (ConsistencyBound.v's [cof_nb]) has the clauses of its normal form
    below [k] ([nf_nb]), and so its faces and their canonical forms
    ([faces_nb], [cof_nb_ccanon]); the unifier of a clause below [k]
    sends the names below [k] to names below [k] ([face_mgu_nb]).

    Source: Written here, following C1a-Conj's Normal.v ([nf]),
    Clauses.v ([face_mgu], [clause_canon]) and Faces.v ([faces]), and
    Unify.v's [solve].

    System: CartesianTarget. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import Unify StrictSort.
From Loquat.CartesianTarget Require Import Domain ConsistencyBound.
Import ListNotations.

(** * Cofibrations and their clauses *)

Lemma cof_nb_ceq k r s : cof_nb k (ceq r s) <-> dim_nb k r /\ dim_nb k s.
Proof.
  unfold cof_nb, gnb, dim_nb; simpl; split; [intros h; injection h; tauto |].
  intros [h1 h2]; rewrite h1, h2; reflexivity.
Qed.

Lemma cof_nb_cor k a b : cof_nb k (cor a b) <-> cof_nb k a /\ cof_nb k b.
Proof.
  unfold cof_nb, gnb; simpl; split; [intros h; injection h; tauto |].
  intros [h1 h2]; rewrite h1, h2; reflexivity.
Qed.

Lemma cof_nb_cand k a b : cof_nb k (cand a b) <-> cof_nb k a /\ cof_nb k b.
Proof.
  unfold cof_nb, gnb; simpl; split; [intros h; injection h; tauto |].
  intros [h1 h2]; rewrite h1, h2; reflexivity.
Qed.

Lemma cof_nb_call k a : cof_nb k (call a) <-> cof_nb (S k) a.
Proof.
  rewrite cof_nb_dup; unfold cof_nb, gnb; simpl; split; [intros h; injection h; tauto |].
  intros h; rewrite h; reflexivity.
Qed.

Lemma cof_nb_cshift k a : cof_nb k a -> cof_nb (S k) (cshift a).
Proof. intros h; exact (cof_nb_subst k (S k) a dshift h (stage_nb_dshift k)). Qed.

Definition eqn_nb (k : nat) (e : eqn) : Prop := dim_nb k (Datatypes.fst e) /\ dim_nb k (Datatypes.snd e).
Definition clause_nb (k : nat) (C : list eqn) : Prop := forall e, In e C -> eqn_nb k e.

Lemma cof_nb_conj k C : clause_nb k C -> cof_nb k (conj C).
Proof.
  induction C as [| e C IH]; intros h; simpl; [reflexivity |].
  apply cof_nb_cand; split; [apply cof_nb_ceq, h; left; reflexivity |].
  apply IH; intros e' he'; apply h; right; exact he'.
Qed.

Lemma cof_nb_dnf k Cs : (forall C, In C Cs -> clause_nb k C) -> cof_nb k (dnf Cs).
Proof.
  induction Cs as [| C Cs IH]; intros h; simpl; [reflexivity |].
  apply cof_nb_cor; split; [apply cof_nb_conj, h; left; reflexivity |].
  apply IH; intros C' hC'; apply h; right; exact hC'.
Qed.

(** A name kept under [∀], moved down. *)
Lemma ddown_nb k r : dim_nb (S k) r -> is_var0 r = false -> dim_nb k (ddown r).
Proof.
  rewrite !dim_nb_iff; destruct r as [| | [| j]]; simpl; intros h h0; try discriminate; lia || tauto.
Qed.

(** The clauses of the normal form of a cofibration below [k] are. *)
Theorem nf_nb a : forall k, cof_nb k a -> forall C, In C (nf a) -> clause_nb k C.
Proof.
  induction a as [r s | a IHa b IHb | a IHa b IHb | a IHa]; intros k h C hC; simpl in hC.
  - apply cof_nb_ceq in h; destruct hC as [<- | []]; intros e [<- | []]; exact h.
  - apply cof_nb_cor in h; apply in_app_iff in hC as [hC | hC];
      [exact (IHa k (proj1 h) C hC) | exact (IHb k (proj2 h) C hC)].
  - apply cof_nb_cand in h; apply in_flat_map in hC as (C1 & h1 & hC).
    apply in_map_iff in hC as (C2 & <- & h2); intros e he; apply in_app_iff in he as [he | he];
      [exact (IHa k (proj1 h) C1 h1 e he) | exact (IHb k (proj2 h) C2 h2 e he)].
  - apply cof_nb_call in h; apply in_map_iff in hC as (C' & <- & hC').
    apply filter_In in hC' as (hC' & hk); unfold keep0 in hk; rewrite forallb_forall in hk.
    intros e he; unfold down0 in he; apply in_map_iff in he as (e' & <- & he').
    apply filter_In in he' as (he' & hr); apply Bool.negb_true_iff in hr.
    pose proof (hk e' he') as hm; rewrite hr in hm; simpl in hm; apply Bool.negb_true_iff in hm.
    unfold mentions0 in hm; apply Bool.orb_false_iff in hm as (hm1 & hm2).
    destruct (IHa (S k) h C' hC' e' he') as (h1 & h2); split;
      [exact (ddown_nb k _ h1 hm1) | exact (ddown_nb k _ h2 hm2)].
Qed.

(** A sorted list's members are the list's, whatever the order. *)
Lemma ssort_sub {A : Type} (ltb : A -> A -> bool) l x : In x (ssort ltb l) -> In x l.
Proof.
  assert (hi : forall e l x, In x (sinsert ltb e l) -> e = x \/ In x l).
  { intros e l' y; induction l' as [| z l' IH]; simpl; [tauto |].
    destruct (ltb e z); [simpl; tauto |]; destruct (ltb z e); simpl; [| tauto].
    intros [<- | h]; [tauto | destruct (IH h); tauto]. }
  induction l as [| y l IH]; simpl; [tauto |]; intros h; destruct (hi _ _ _ h); auto.
Qed.

Lemma cdims_nb k C : clause_nb k C -> forall r, In r (cdims C) -> dim_nb k r.
Proof.
  intros h r [<- | [<- | hr]]; [reflexivity | reflexivity |].
  apply in_flat_map in hr as (e & he & hr); destruct hr as [<- | [<- | []]]; apply h, he.
Qed.

(** A clause's canonical form names only what the clause names. *)
Lemma clause_canon_nb k C : clause_nb k C -> clause_nb k (clause_canon C).
Proof.
  intros h e he; unfold clause_canon in he; apply ssort_sub, filter_In in he as (he & _).
  unfold cands in he; apply in_map_iff in he as ([r s] & <- & he); apply filter_In in he as (he & _).
  apply in_prod_iff in he as (h1 & h2); apply (cdims_nb k C h) in h1, h2.
  unfold Loquat.CartesianInterval.Faces.orient; destruct (_ <? _); split; assumption.
Qed.

Theorem faces_nb k a : cof_nb k a -> forall C, In C (faces a) -> clause_nb k C.
Proof.
  intros h C hC; unfold faces in hC; destruct (decide [] a); [destruct hC |].
  apply ssort_sub, filter_In in hC as (hC & _); unfold canon_clauses in hC.
  apply in_map_iff in hC as (C' & <- & hC); apply filter_In in hC as (hC & _).
  exact (clause_canon_nb k C' (nf_nb a k h C' hC)).
Qed.

Lemma cof_nb_ccanon k a : cof_nb k a -> cof_nb k (ccanon a).
Proof. intros h; apply cof_nb_dnf, faces_nb, h. Qed.

Lemma cof_nb_cread k a : cof_nb k a -> cof_nb k (cread a).
Proof. intros h; unfold cread; destruct (decide [] a); [reflexivity | apply cof_nb_ccanon, h]. Qed.

(** The unifier of a clause below [k] keeps names below [k]. *)
Lemma solve_nb k C : clause_nb k C ->
  forall theta theta', stage_nb k k theta -> solve theta C = Some theta' -> stage_nb k k theta'.
Proof.
  induction C as [| [r s] C IH]; intros hC theta theta' ht hs; simpl in hs.
  { injection hs as <-; exact ht. }
  assert (hC' : clause_nb k C) by (intros e he; apply hC; right; exact he).
  destruct (hC (r, s) (or_introl eq_refl)) as (hr & hs'); simpl in hr, hs'.
  pose proof (dim_nb_subst _ _ _ _ hr ht) as hr'; pose proof (dim_nb_subst _ _ _ _ hs' ht) as hs''.
  assert (ha : forall n t, dim_nb k t -> stage_nb k k (assign theta n t)).
  { intros n t htn i hi; unfold assign; specialize (ht i hi).
    apply dim_nb_iff in ht; destruct (theta i) as [| | j]; simpl; [reflexivity | reflexivity |].
    unfold dassign; destruct (Nat.eqb j n); [exact htn | apply dim_nb_iff; exact ht]. }
  destruct (dim_eqb _ _); [exact (IH hC' theta theta' ht hs) |].
  destruct (dsubst theta r) as [| | n] eqn:E1, (dsubst theta s) as [| | m] eqn:E2;
    try discriminate; refine (IH hC' _ theta' (ha _ _ _) hs); assumption.
Qed.

Theorem face_mgu_nb k C : clause_nb k C -> stage_nb k k (face_mgu C).
Proof.
  intros h; unfold face_mgu; destruct (solve dvar C) as [theta |] eqn:E;
    [exact (solve_nb k C h dvar theta (stage_nb_dvar k k (le_n k)) E) | apply stage_nb_dvar; lia].
Qed.
