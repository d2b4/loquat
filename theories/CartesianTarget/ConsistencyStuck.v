(** Stuck compositions below a bound, for C5's consistency (part
    (c3a) of docs/plans/c5-cons.md): DomainCom.v's systems over clauses
    and its compositions at [bool], the natural numbers and the empty
    type write terms below [k] ([rsys_nb], [rcom_stuck_nb],
    [rcom_nat_nb]) and give readings below [k] ([rnb_stuck],
    [rnb_stuck_nat], [rnb_stuck_empty]) from a tube one higher, read at
    the unifiers of the clauses of its cofibration.

    Source: Written here, following C5's DomainCom.v and StageLaws.v's
    [rrel_stuck] and its siblings.

    System: CartesianTarget. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import DomainCom ConsistencyBound ConsistencyClauses
  ConsistencyReadings.
Import ListNotations.

(** * Reading normal forms *)

Lemma rnb_opt k o : (forall t, o = Some t -> tm_nb k t) -> rnb k (opt_rd o).
Proof. destruct o as [t |]; simpl; intros h; [exact (h t eq_refl) | exact I]. Qed.

Lemma rnfo_nb k a t : rnb k a -> rnfo a = Some t -> tm_nb k t.
Proof.
  destruct a; simpl; intros h e; try discriminate; injection e as <-; try reflexivity; exact h.
Qed.

(** * Normal forms written by DomainCom.v *)

Lemma tm_nb_tsplit k a t b u :
  cof_nb k a -> tm_nb k t -> cof_nb k b -> tm_nb k u -> tm_nb k (tsplit a t b u).
Proof.
  unfold tm_nb, cof_nb, gnb; intros h1 h2 h3 h4; simpl; rewrite h1, h2, h3, h4; reflexivity.
Qed.

(** A composition, whose type and tube are under the binder of its
    direction. *)
Lemma tm_nb_com k A r r' a t b :
  ty_nb (S k) A -> dim_nb k r -> dim_nb k r' -> cof_nb k a -> tm_nb (S k) t -> tm_nb k b ->
  tm_nb k (com A r r' a t b).
Proof.
  rewrite ty_nb_dup, tm_nb_dup; unfold tm_nb, cof_nb, dim_nb, gnb.
  intros h1 h2 h3 h4 h5 h6; simpl; rewrite h1, h2, h3, h4, h5, h6; reflexivity.
Qed.

Lemma rsys_nb k Cs f T :
  (forall C, In C Cs -> clause_nb k C) ->
  (forall C t, In C Cs -> clause_ok C = true -> f C = Some t -> tm_nb k t) ->
  rsys Cs f = Some T -> tm_nb k T.
Proof.
  revert T; induction Cs as [| C Cs IH]; intros T hC hf e; simpl in e.
  { injection e as <-; reflexivity. }
  destruct (clause_ok C) eqn:Eok.
  - destruct (f C) as [t |] eqn:Ef; [| discriminate].
    destruct (rsys Cs f) as [T' |] eqn:Es; [| discriminate]; injection e as <-.
    apply tm_nb_tsplit; [apply cof_nb_conj, hC; left; reflexivity | exact (hf C t (or_introl eq_refl) Eok Ef)
                        | apply cof_nb_dnf; intros C' h; apply hC; right; exact h |].
    apply (IH T'); [intros C' h; apply hC; right; exact h | intros C' t' h; apply hf; right; exact h | reflexivity].
  - destruct (rsys Cs f) as [T' |] eqn:Es; [| discriminate]; injection e as <-.
    apply tm_nb_tsplit; [apply cof_nb_conj, hC; left; reflexivity | reflexivity
                        | apply cof_nb_dnf; intros C' h; apply hC; right; exact h |].
    apply (IH T'); [intros C' h; apply hC; right; exact h | intros C' t' h; apply hf; right; exact h | reflexivity].
Qed.

(** The clauses over which a stuck composition reads its tube. *)
Lemma stuck_clauses_nb k a : cof_nb k a -> forall C, In C (nf (cshift (ccanon a))) -> clause_nb (S k) C.
Proof. intros h; apply nf_nb, cof_nb_cshift, cof_nb_ccanon, h. Qed.

Lemma rcom_stuck_nb k A r r' a f b T :
  ty_nb (S k) A -> dim_nb k r -> dim_nb k r' -> cof_nb k a -> tm_nb k b ->
  (forall C t, In C (nf (cshift (ccanon a))) -> clause_ok C = true -> f C = Some t -> tm_nb (S k) t) ->
  rcom_stuck A r r' a f b = Some T -> tm_nb k T.
Proof.
  intros hA hr hr' ha hb hf e; unfold rcom_stuck in e.
  destruct (rsys _ f) as [Ts |] eqn:Es; [| discriminate]; injection e as <-.
  apply tm_nb_com; try assumption; [apply cof_nb_ccanon, ha |].
  exact (rsys_nb (S k) _ f Ts (stuck_clauses_nb k a ha) hf Es).
Qed.

(** The branches read off a tube one higher at a clause's unifier. *)
Lemma tube_branch_nb k a t :
  cof_nb k a -> vnb (S k) t ->
  forall C u, In C (nf (cshift (ccanon a))) -> clause_ok C = true -> rnfo (t (face_mgu C)) = Some u ->
  tm_nb (S k) u.
Proof.
  intros ha ht C u hC _ e; apply (rnfo_nb (S k) (t (face_mgu C))); [| exact e].
  apply ht, face_mgu_nb, (stuck_clauses_nb k a ha C hC).
Qed.

Lemma rnb_stuck k r r' a t b :
  dim_nb k r -> dim_nb k r' -> cof_nb k a -> vnb (S k) t -> rnb k b -> rnb k (rstuck r r' a t b).
Proof.
  intros hr hr' ha ht hb; unfold rstuck.
  destruct (rnfo b) as [bn |] eqn:Eb; [| exact I]; pose proof (rnfo_nb k b bn hb Eb) as hbn.
  destruct (andb _ _); [exact hbn |]; apply rnb_opt; intros T e.
  refine (rcom_stuck_nb k TBool r r' a _ bn T eq_refl hr hr' ha hbn _ e).
  exact (tube_branch_nb k a t ha ht).
Qed.

Lemma tm_nb_npred k t : tm_nb k t -> tm_nb k (npred t).
Proof. destruct t; simpl; intros h; try reflexivity; exact (tm_nb_tsucc k _ h). Qed.

Lemma rcom_nat_nb k r r' a b : forall f T,
  dim_nb k r -> dim_nb k r' -> cof_nb k a -> tm_nb k b ->
  (forall C t, In C (nf (cshift (ccanon a))) -> clause_ok C = true -> f C = Some t -> tm_nb (S k) t) ->
  rcom_nat r r' a f b = Some T -> tm_nb k T.
Proof.
  induction b; intros f T hr hr' ha hb hf e; simpl in e;
    try exact (rcom_stuck_nb k TNat r r' a f _ T eq_refl hr hr' ha hb hf e).
  - destruct (sys_forall _ f is_zero); [injection e as <-; reflexivity |].
    exact (rcom_stuck_nb k TNat r r' a f _ T eq_refl hr hr' ha hb hf e).
  - destruct (sys_forall _ f is_succb); [| exact (rcom_stuck_nb k TNat r r' a f _ T eq_refl hr hr' ha hb hf e)].
    destruct (rcom_nat r r' a _ b) as [u |] eqn:Eu; [| discriminate]; injection e as <-.
    assert (hu : tm_nb k u).
    { refine (IHb _ u hr hr' ha (tm_nb_tsucc k b hb) _ Eu).
      intros C t hC hok ef; destruct (f C) as [t' |] eqn:Ef; [| discriminate].
      injection ef as <-; exact (tm_nb_npred (S k) t' (hf C t' hC hok Ef)). }
    unfold tm_nb, gnb in *; simpl; rewrite hu; reflexivity.
Qed.

Lemma rnb_stuck_nat k r r' a t b :
  dim_nb k r -> dim_nb k r' -> cof_nb k a -> vnb (S k) t -> rnb k b -> rnb k (rstuck_nat r r' a t b).
Proof.
  intros hr hr' ha ht hb; unfold rstuck_nat.
  destruct (rnfo b) as [bn |] eqn:Eb; [| exact I]; apply rnb_opt; intros T e.
  exact (rcom_nat_nb k r r' a bn _ T hr hr' ha (rnfo_nb k b bn hb Eb) (tube_branch_nb k a t ha ht) e).
Qed.

Lemma rnb_stuck_empty k r r' a t b :
  dim_nb k r -> dim_nb k r' -> cof_nb k a -> vnb (S k) t -> rnb k b -> rnb k (rstuck_empty r r' a t b).
Proof.
  intros hr hr' ha ht hb; unfold rstuck_empty.
  destruct (rnfo b) as [bn |] eqn:Eb; [| exact I]; apply rnb_opt; intros T e.
  exact (rcom_stuck_nb k TEmpty r r' a _ bn T eq_refl hr hr' ha (rnfo_nb k b bn hb Eb)
           (tube_branch_nb k a t ha ht) e).
Qed.
