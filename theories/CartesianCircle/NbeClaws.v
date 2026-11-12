(** The laws of C3's relations of NbePer.v stated, as C1c states them,
    and moved along the head of either closure; and the interchange of
    two Glue closures' [unglue]s, proved over any partial equivalences.
    NbePerLaws.v proves the laws.

    Source: Written here, following C2's NbeClaws.v (CartesianGlue),
    unchanged, and through it C1c's NbePerLaws.v (CartesianPiSigma),
    its [claws] and [cteq_laws], and through it
    Abel, Normalization by Evaluation: Dependent Types and
    Impredicativity, habilitation thesis, LMU München, §4.4 (p. 46): the
    PER [Π A F] of a PER [A] and a family [F] of PERs, and the
    universes, proved PERs simultaneously with their definition, with
    their extension functions respecting their equality. The heads and
    the interchange are new with C2's Glue types: [cteq] compares a
    closure with the head of the other, and asks that the [unglue]s of
    two Glue closures interchange (NbePer.v).

    System: CartesianCircle. Layer: algorithms.

    License: MIT. *)

From Loquat.CartesianCircle Require Export NbeS1Laws.

(** * The laws stated *)

(** At a closure equal to another, [cper] is the other's relation, and
    a partial equivalence. *)
Definition claws (A : ty) (rho : cenv) (delta : stage) (A' : ty) (rho' : cenv)
  (delta' : stage) : Prop :=
  (forall c c', cper A rho delta c c' <-> cper A' rho' delta' c c') /\
  (forall c c', cper A rho delta c c' -> cper A rho delta c' c) /\
  (forall c c' c'', cper A rho delta c c' -> cper A rho delta c' c'' ->
     cper A rho delta c c'').

(** Two closures equal to a third have the same relation. *)
Lemma claws_move B rho1 delta1 rho2 delta2 B' rho' delta' :
  (forall rho delta, cteq B rho delta B' rho' delta' -> claws B rho delta B' rho' delta') ->
  cteq B rho1 delta1 B' rho' delta' -> cteq B rho2 delta2 B' rho' delta' ->
  forall c c', cper B rho1 delta1 c c' <-> cper B rho2 delta2 c c'.
Proof.
  intros L H1 H2 c c'. rewrite (proj1 (L _ _ H1)), (proj1 (L _ _ H2)). reflexivity.
Qed.

Lemma claws_refl A rho delta A' rho' delta' c c' :
  claws A rho delta A' rho' delta' -> cper A rho delta c c' -> cper A rho delta c c.
Proof. intros (_ & S & T) H. eapply T; [exact H | apply S, H]. Qed.

(** The laws of two equal closures: [claws], symmetry, and
    transitivity on either side. *)
Definition cteq_laws (A : ty) (rho : cenv) (delta : stage) (A' : ty) (rho' : cenv)
  (delta' : stage) : Prop :=
  claws A rho delta A' rho' delta' /\
  cteq A' rho' delta' A rho delta /\
  (forall A'' rho'' delta'', cteq A rho delta A'' rho'' delta'' ->
     cteq A' rho' delta' A'' rho'' delta'') /\
  (forall A'' rho'' delta'', cteq A' rho' delta' A'' rho'' delta'' ->
     cteq A rho delta A'' rho'' delta'').

(** * The laws along heads *)

Lemma cteq_laws_head_l A rho delta A' rho' delta' :
  cteq_laws A rho delta A' rho' delta' <-> cteq_laws (ty_head A delta) rho delta A' rho' delta'.
Proof.
  unfold cteq_laws, claws. setoid_rewrite <- cper_head.
  setoid_rewrite <- cteq_head_l. setoid_rewrite <- (cteq_head_r A' rho' delta' A).
  reflexivity.
Qed.

Lemma cteq_laws_head_r A rho delta A' rho' delta' :
  cteq_laws A rho delta A' rho' delta' <-> cteq_laws A rho delta (ty_head A' delta') rho' delta'.
Proof.
  unfold cteq_laws, claws. setoid_rewrite <- (cper_head A'). setoid_rewrite <- cteq_head_l.
  reflexivity.
Qed.

(** * The interchange of [unglue]s *)

(** [U] and [U'] interchange in [R] on computations related by [P]:
    two computations whose images by one of them relate also relate
    across. NbePer.v asks it of the [unglue]s of two Glue closures,
    with [R] the relation of [B] and [P] that of [T] where the
    cofibration holds. *)
Definition ich (R P : comp -> comp -> Prop) (U U' : comp -> comp) : Prop :=
  (forall c c', creg c -> creg c' -> R (U c) (U c') -> P c c' -> R (U c) (U' c')) /\
  (forall c c', creg c -> creg c' -> R (U' c) (U' c') -> P c c' -> R (U c) (U' c')).

Definition per (R : comp -> comp -> Prop) : Prop :=
  (forall x y, R x y -> R y x) /\ (forall x y z, R x y -> R y z -> R x z).

Section Interchange.

Variables (R P : comp -> comp -> Prop).
Hypotheses (HR : per R) (HP : per P).

(** On related computations, the four images relate as soon as one
    side's do. *)
Lemma ich_four U U' c c' : ich R P U U' -> creg c -> creg c' -> P c c' ->
  R (U c) (U c') \/ R (U' c) (U' c') ->
  R (U c) (U c') /\ R (U' c) (U' c') /\ R (U c) (U' c') /\ R (U' c) (U c').
Proof.
  destruct HR as (Rs & Rt), HP as (Ps & Pt). intros (I1 & I2) Rc Rc' H.
  assert (Pc : P c c) by (eapply Pt; [exact H | apply Ps, H]).
  assert (Pc' : P c' c') by (eapply Pt; [apply Ps, H | exact H]).
  intros [E | E].
  - assert (E1 : R (U c) (U' c)) by (apply I1; [| | eapply Rt; [exact E | apply Rs, E] |]; assumption).
    assert (E2 : R (U c) (U' c')) by (apply I1; assumption).
    split; [exact E | split; [| split; [exact E2 |]]].
    + eapply Rt; [apply Rs, E1 | exact E2].
    + eapply Rt; [apply Rs, E1 | exact E].
  - assert (E1 : R (U c) (U' c)) by (apply I2; [| | eapply Rt; [exact E | apply Rs, E] |]; assumption).
    assert (E2 : R (U c) (U' c')) by (apply I2; assumption).
    assert (E3 : R (U c) (U c')).
    { assert (E4 : R (U c') (U' c'))
        by (apply I2; [| | eapply Rt; [apply Rs, E | exact E] |]; assumption).
      eapply Rt; [exact E2 | apply Rs, E4]. }
    split; [exact E3 | split; [exact E | split; [exact E2 |]]].
    eapply Rt; [apply Rs, E1 | exact E3].
Qed.

Lemma ich_sym U U' : ich R P U U' -> ich R P U' U.
Proof.
  intros I. split; intros c c' Rc Rc' E H;
    refine (proj2 (proj2 (proj2 (ich_four _ _ _ _ I Rc Rc' H _)))); tauto.
Qed.

(** Two maps that interchange with a third interchange with each other. *)
Lemma ich_trans U U' U'' : ich R P U U' -> ich R P U U'' -> ich R P U' U''.
Proof.
  destruct HR as (Rs & Rt). intros I I'.
  assert (K : forall c c', creg c -> creg c' -> P c c' -> R (U c) (U c') ->
            R (U' c) (U'' c')).
  { intros c c' Rc Rc' H E.
    destruct (ich_four _ _ _ _ I Rc Rc' H (or_introl E)) as (_ & _ & _ & E1).
    destruct (ich_four _ _ _ _ I' Rc Rc' H (or_introl E)) as (_ & _ & E2 & _).
    eapply Rt; [exact E1 | eapply Rt; [apply Rs, E | exact E2]]. }
  split; intros c c' Rc Rc' E H; apply K; try assumption.
  - exact (proj1 (ich_four _ _ _ _ I Rc Rc' H (or_intror E))).
  - exact (proj1 (ich_four _ _ _ _ I' Rc Rc' H (or_intror E))).
Qed.

Lemma ich_trans_r U U' U'' : ich R P U U' -> ich R P U' U'' -> ich R P U U''.
Proof. intros I I'. apply (ich_trans U'); [apply ich_sym |]; assumption. Qed.

End Interchange.

(** [ich] holds along equivalent relations. *)
Lemma ich_iff R P R' P' U U' :
  (forall x y, R x y <-> R' x y) -> (forall x y, P x y <-> P' x y) ->
  ich R P U U' -> ich R' P' U U'.
Proof.
  intros ER EP (I1 & I2). split; intros c c' Rc Rc' E H; apply ER;
    [apply I1 | apply I2]; try apply ER; try apply EP; assumption.
Qed.
