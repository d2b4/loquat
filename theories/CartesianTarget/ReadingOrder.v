(** The laws of an order on C5's readings, stated once over any order
    [R] with the heads of its readings compatible: the heads that
    compositions test, the projections of the new readings, the
    successor, and the clauses of a composition at sums and identity
    types. FuelOrder.v, SubstOrderLaws.v, SubstOrderSup.v and
    LiftOrder.v instantiate them.

    Source: Written here, stating over [R] the laws that C5's orders each had on their own.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Export DomainCom.

(** * Orders on readings *)

(** [rd_fits R a b]: either [a] is out of fuel, or [a] and [b] have
    the same head, equal normal forms at [RNf], and payloads related by
    [R] at the new readings. *)
Definition rd_fits (R : rd -> rd -> Prop) (a b : rd) : Prop :=
  match a, b with
  | RBot, _ => True
  | RNf t, RNf t' => t = t'
  | RNe _ _ _ _, RNe _ _ _ _ | RLam _ _ _, RLam _ _ _ | RPair _ _, RPair _ _ | RPath _, RPath _
  | RGlue _, RGlue _ | RHcom _ _ _ _ _, RHcom _ _ _ _ _ | RCode _ _ _, RCode _ _ _ => True
  | RInl a1, RInl b1 | RInr a1, RInr b1 => R a1 b1
  | RIdPair c a1, RIdPair c' b1 => c = c' /\ R a1 b1
  | _, _ => False
  end.

Record rd_order (R : rd -> rd -> Prop) : Prop := {
  ord_bot : forall b, R RBot b;
  ord_refl : forall a, R a a;
  ord_fits : forall a b, R a b -> rd_fits R a b;
}.

(** An order at every stage. *)
Definition vord (R : rd -> rd -> Prop) (v v' : val) : Prop :=
  forall sigma, R (v sigma) (v' sigma).

(** A step of the proofs below: [intros] of what [rd_fits] left, then
    the reading is equal, out of fuel, or the payload itself. *)
Local Ltac close_rd HR :=
  simpl; try contradiction; intros;
  first [ apply (ord_refl _ HR) | apply (ord_bot _ HR) | subst; apply (ord_refl _ HR) | tauto ].

Section Laws.
  Context {R : rd -> rd -> Prop} (HR : rd_order R).

  (** The heads that compositions test keep, and that only [RBot]
      gains. *)
  Local Ltac head a b H :=
    intros H; generalize (ord_fits _ HR _ _ H); clear H; destruct a, b; simpl; try contradiction; auto.

  Lemma is_rinl_le a b : R a b -> is_rinl a = true -> is_rinl b = true.
  Proof. head a b H. Qed.
  Lemma is_rinr_le a b : R a b -> is_rinr a = true -> is_rinr b = true.
  Proof. head a b H. Qed.
  Lemma is_ridpair_le a b : R a b -> is_ridpair a = true -> is_ridpair b = true.
  Proof. head a b H. Qed.

  Lemma is_rinl_gap a b : R a b -> is_rinl b = true -> a = RBot \/ is_rinl a = true.
  Proof. head a b H. Qed.
  Lemma is_rinr_gap a b : R a b -> is_rinr b = true -> a = RBot \/ is_rinr a = true.
  Proof. head a b H. Qed.
  Lemma is_ridpair_gap a b : R a b -> is_ridpair b = true -> a = RBot \/ is_ridpair a = true.
  Proof. head a b H. Qed.

  (** An element of an identity type above another holds its
      cofibration. *)
  Lemma ridpair_head_le c p b : R (RIdPair c p) b -> exists p', b = RIdPair c p'.
  Proof.
    intros H; generalize (ord_fits _ HR _ _ H); clear H; destruct b; simpl; try contradiction.
    intros (-> & _); eauto.
  Qed.

  (** * The successor and the projections of the new readings *)

  Lemma ord_succ a b : R a b -> R (rsucc a) (rsucc b).
  Proof.
    intros H; generalize (ord_fits _ HR _ _ H); clear H.
    destruct a, b; close_rd HR.
  Qed.

  Lemma ord_pred x x' : vord R x x' -> vord R (vpred x) (vpred x').
  Proof.
    intros H sigma; unfold vpred; generalize (ord_fits _ HR _ _ (H sigma)); clear H.
    destruct (x sigma), (x' sigma); simpl; try contradiction; intros;
      first [ apply (ord_bot _ HR) | subst; destruct t0; apply (ord_refl _ HR) | apply (ord_refl _ HR) ].
  Qed.

  Lemma ord_out x x' : vord R x x' -> vord R (vout x) (vout x').
  Proof.
    intros H sigma; unfold vout; generalize (ord_fits _ HR _ _ (H sigma)); clear H.
    destruct (x sigma), (x' sigma); close_rd HR.
  Qed.

  Lemma ord_idpath x x' : vord R x x' -> vord R (vidpath x) (vidpath x').
  Proof.
    intros H sigma; unfold vidpath; generalize (ord_fits _ HR _ _ (H sigma)); clear H.
    destruct (x sigma), (x' sigma); close_rd HR.
  Qed.
End Laws.

(** * Clauses of a composition at sums and identity types *)

Lemma clauses_forall_le (R : rd -> rd -> Prop) Cs T T' p :
  (forall sigma, R (T sigma) (T' sigma)) -> (forall a b, R a b -> p a = true -> p b = true) ->
  clauses_forall Cs T p = true -> clauses_forall Cs T' p = true.
Proof.
  intros H Hp; unfold clauses_forall; rewrite !forallb_forall; intros Hall C Hin.
  specialize (Hall C Hin); destruct (clause_ok C); [| reflexivity].
  exact (Hp _ _ (H _) Hall).
Qed.

(** A head that a branch shows above but not below was out of fuel
    below. *)
Lemma clauses_forall_gap (R : rd -> rd -> Prop) Cs T T' p :
  (forall sigma, R (T sigma) (T' sigma)) -> (forall a b, R a b -> p b = true -> a = RBot \/ p a = true) ->
  clauses_forall Cs T p = false -> clauses_forall Cs T' p = true ->
  exists C, In C Cs /\ clause_ok C = true /\ T (dcomp dvar (face_mgu C)) = RBot.
Proof.
  intros H Hp; unfold clauses_forall; induction Cs as [| C Cs IH]; simpl; [discriminate |].
  intros Hf Hu; apply andb_prop in Hu as [Hu1 Hu2].
  destruct (clause_ok C) eqn:Ec; simpl in *.
  - destruct (p (T (dcomp dvar (face_mgu C)))) eqn:Ep; simpl in Hf.
    + destruct (IH Hf Hu2) as (C' & Hin & Hc & HT); exists C'; auto.
    + destruct (Hp _ _ (H (dcomp dvar (face_mgu C))) Hu1) as [HT | HT]; [| congruence].
      exists C; auto.
  - destruct (IH Hf Hu2) as (C' & Hin & Hc & HT); exists C'; auto.
Qed.

(** The cofibration of a composition at an identity type is the same
    when all its branches are pairs, since an order of pairs keeps
    their cofibrations. *)
Lemma vidcof_le {R : rd -> rd -> Prop} (HR : rd_order R) r r' Cs T T' cb :
  (forall sigma, R (T sigma) (T' sigma)) -> clauses_forall Cs T is_ridpair = true ->
  vidcof r r' Cs T cb = vidcof r r' Cs T' cb.
Proof.
  intros H; unfold clauses_forall, vidcof; induction Cs as [| C Cs IH]; simpl; [reflexivity |].
  intros Hall; apply andb_prop in Hall as [H1 H2]; rewrite (IH H2).
  destruct (clause_ok C); [| reflexivity].
  pose proof (H (dcomp dvar (face_mgu C))) as HC.
  destruct (T (dcomp dvar (face_mgu C))); simpl in H1; try discriminate.
  destruct (ridpair_head_le HR _ _ _ HC) as (p' & ->); reflexivity.
Qed.
