(** A model of C1c in closed terms over the two-point interval: the
    size of types, and equality of closed types and of closed terms at
    a type, by recursion on size, with the equations that unfold it.

    Source: Written here, following Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, §3 (pp. 6–8), whose forced equality of
    types (rules Pi-E, Si-E and Pa-E, p. 7) and of terms (Cases Pi-C,
    Si-C and Pa-C, p. 8) these relations restate. Departures:
    - Terms are related by the untyped reduction of
      [ModelReduction.v], with no typing and no judgmental equality,
      and only at the points 0 and 1: the model shows consistency, not
      canonicity, and so has none of the paper's quantification over
      substitutions [f : J → I].
    - C1c's types have no reduction, so the relations are defined by
      recursion on the size of a type, as C1b's [Computability.v]
      does, through a bound [n] that [fuel_irr] shows irrelevant.
    - Two terms are equal at [Σx:A.B] when their first projections are
      equal at [A] and their second ones at [B[u/x]] for every [u]
      equal to the first projection of the left one, so that the
      relation is closed under reduction before it is known to be
      symmetric. Two terms are equal at a path type when the endpoints
      of each are equal to the type's endpoints.
    - There is no predicate of computable types beside the relations,
      which are shown partial equivalences (ModelPer.v); the families
      of related Π and Σ types are related at related arguments, which
      joins the paper's Pi-C and Pi-E (pp. 6–7). The lines of related
      path types are related at the points 0 and 1, where the paper's
      [Path] has one type.

    System: CartesianPiSigma. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Export Valuations.
From Loquat.CartesianPiSigma Require Export ModelReduction SubstLaws.
Import ListNotations.

(** * The size of a type *)

Fixpoint ty_size (A : ty) : nat :=
  match A with
  | TBool => 1
  | TPi A B | TSigma A B => S (ty_size A + ty_size B)
  | TPath A _ _ => S (ty_size A)
  end.

Lemma ty_size_pos A : 0 < ty_size A.
Proof. destruct A; simpl; lia. Qed.

Lemma ty_size_dsubst sigma A : ty_size (ty_dsubst sigma A) = ty_size A.
Proof. revert sigma; induction A; intros sigma; simpl; auto. Qed.

Lemma ty_size_subst tau A : ty_size (ty_subst tau A) = ty_size A.
Proof. revert tau; induction A; intros tau; simpl; auto. Qed.

Lemma ty_size_ren xi A : ty_size (ty_ren xi A) = ty_size A.
Proof. revert xi; induction A; intros xi; simpl; auto. Qed.

Lemma ty_size_dsubst1 r A : ty_size (ty_dsubst1 r A) = ty_size A.
Proof. apply ty_size_dsubst. Qed.

Lemma ty_size_subst1 u A : ty_size (ty_subst1 u A) = ty_size A.
Proof. apply ty_size_subst. Qed.

Lemma ty_size_ind (P : ty -> Prop) :
  (forall A, (forall B, ty_size B < ty_size A -> P B) -> P A) ->
  forall A, P A.
Proof.
  intros H A; remember (ty_size A) as n eqn:E; revert A E.
  induction n as [n IH] using lt_wf_ind; intros A ->.
  apply H; intros B HB; exact (IH _ HB B eq_refl).
Qed.

(** * The relations *)

Definition is_bool (c : tm) : Prop := c = ttrue \/ c = tfalse.

(** [teqn n A A'] and [stmn n A t t'], for [n] at least the size of
    [A]. *)
Fixpoint stmn (n : nat) (A : ty) (t t' : tm) {struct n} : Prop :=
  match n with
  | 0 => False
  | S n =>
      match A with
      | TBool => exists c, is_bool c /\ whsteps t c /\ whsteps t' c
      | TPi A B =>
          forall u u', stmn n A u u' ->
            stmn n (ty_subst1 u B) (app t u) (app t' u')
      | TSigma A B =>
          stmn n A (fst t) (fst t') /\
          forall u, stmn n A u (fst t) -> stmn n (ty_subst1 u B) (snd t) (snd t')
      | TPath A a0 a1 =>
          stmn n (ty_dsubst1 d0 A) (papp t d0) a0 /\
          stmn n (ty_dsubst1 d0 A) (papp t' d0) a0 /\
          stmn n (ty_dsubst1 d1 A) (papp t d1) a1 /\
          stmn n (ty_dsubst1 d1 A) (papp t' d1) a1
      end
  end.

Fixpoint teqn (n : nat) (A A' : ty) {struct n} : Prop :=
  match n with
  | 0 => False
  | S n =>
      match A, A' with
      | TBool, TBool => True
      | TPi A B, TPi A' B' | TSigma A B, TSigma A' B' =>
          teqn n A A' /\
          forall u u', stmn n A u u' -> teqn n (ty_subst1 u B) (ty_subst1 u' B')
      | TPath A a0 a1, TPath A' a0' a1' =>
          (forall z, teqn n (ty_dsubst1 (bdim z) A) (ty_dsubst1 (bdim z) A')) /\
          stmn n (ty_dsubst1 d0 A) a0 a0' /\ stmn n (ty_dsubst1 d1 A) a1 a1'
      | _, _ => False
      end
  end.

Lemma fuel_irr n : forall m A, ty_size A <= n -> ty_size A <= m ->
  (forall A', teqn n A A' <-> teqn m A A') /\
  (forall t t', stmn n A t t' <-> stmn m A t t').
Proof.
  induction n as [| n IH]; intros [| m] A Hn Hm;
    try (pose proof (ty_size_pos A); lia).
  destruct A as [| A B | A B | A a0 a1]; cbn [ty_size] in Hn, Hm.
  - split; [intros [] |]; reflexivity.
  - assert (IA := IH m A ltac:(lia) ltac:(lia)).
    assert (IB : forall u, (forall X, teqn n (ty_subst1 u B) X <-> teqn m (ty_subst1 u B) X)
                 /\ forall t t', stmn n (ty_subst1 u B) t t' <-> stmn m (ty_subst1 u B) t t')
      by (intros u; apply IH; rewrite ty_size_subst1; lia).
    split; [intros [] |]; cbn [teqn stmn]; try reflexivity;
      try setoid_rewrite (proj1 IA); try setoid_rewrite (proj2 IA);
      try setoid_rewrite (fun u => proj1 (IB u));
      try setoid_rewrite (fun u => proj2 (IB u)); reflexivity.
  - assert (IA := IH m A ltac:(lia) ltac:(lia)).
    assert (IB : forall u, (forall X, teqn n (ty_subst1 u B) X <-> teqn m (ty_subst1 u B) X)
                 /\ forall t t', stmn n (ty_subst1 u B) t t' <-> stmn m (ty_subst1 u B) t t')
      by (intros u; apply IH; rewrite ty_size_subst1; lia).
    split; [intros [] |]; cbn [teqn stmn]; try reflexivity;
      try setoid_rewrite (proj1 IA); try setoid_rewrite (proj2 IA);
      try setoid_rewrite (fun u => proj1 (IB u));
      try setoid_rewrite (fun u => proj2 (IB u)); reflexivity.
  - assert (IZ : forall r, (forall X, teqn n (ty_dsubst1 r A) X <-> teqn m (ty_dsubst1 r A) X)
                 /\ forall t t', stmn n (ty_dsubst1 r A) t t' <-> stmn m (ty_dsubst1 r A) t t')
      by (intros r; apply IH; rewrite ty_size_dsubst1; lia).
    split; [intros [] |]; cbn [teqn stmn]; try reflexivity;
      try setoid_rewrite (fun r => proj1 (IZ r));
      try setoid_rewrite (fun r => proj2 (IZ r)); reflexivity.
Qed.

(** Equality of closed types, and of closed terms at a type. *)
Definition teq (A A' : ty) : Prop := teqn (ty_size A) A A'.
Definition sty (A : ty) (t t' : tm) : Prop := stmn (ty_size A) A t t'.

Lemma teqn_of n A A' : teq A A' -> ty_size A <= n -> teqn n A A'.
Proof. intros H Hn; exact (proj2 (proj1 (fuel_irr n _ A Hn (le_n _)) A') H). Qed.

Lemma teq_of n A A' : teqn n A A' -> ty_size A <= n -> teq A A'.
Proof. intros H Hn; exact (proj1 (proj1 (fuel_irr n _ A Hn (le_n _)) A') H). Qed.

Lemma stmn_of n A t t' : sty A t t' -> ty_size A <= n -> stmn n A t t'.
Proof. intros H Hn; exact (proj2 (proj2 (fuel_irr n _ A Hn (le_n _)) t t') H). Qed.

Lemma sty_of n A t t' : stmn n A t t' -> ty_size A <= n -> sty A t t'.
Proof. intros H Hn; exact (proj1 (proj2 (fuel_irr n _ A Hn (le_n _)) t t') H). Qed.

Ltac size_le := cbn [ty_size]; rewrite ?ty_size_subst1, ?ty_size_dsubst1; lia.

(** * Unfolding *)

Lemma teq_bool : teq TBool TBool.
Proof. exact I. Qed.

Lemma teq_pi A B A' B' :
  teq (TPi A B) (TPi A' B') <->
  teq A A' /\
  forall u u', sty A u u' -> teq (ty_subst1 u B) (ty_subst1 u' B').
Proof.
  unfold teq at 1; cbn [ty_size teqn].
  split; intros [HA HB]; split.
  - apply (teq_of _ _ _ HA); size_le.
  - intros u u' Hu; eapply teq_of;
      [apply HB; eapply stmn_of; [exact Hu | size_le] | size_le].
  - apply (teqn_of _ _ _ HA); size_le.
  - intros u u' Hu; eapply teqn_of;
      [apply HB; eapply sty_of; [exact Hu | size_le] | size_le].
Qed.

Lemma teq_sigma A B A' B' :
  teq (TSigma A B) (TSigma A' B') <->
  teq A A' /\
  forall u u', sty A u u' -> teq (ty_subst1 u B) (ty_subst1 u' B').
Proof.
  unfold teq at 1; cbn [ty_size teqn].
  split; intros [HA HB]; split.
  - apply (teq_of _ _ _ HA); size_le.
  - intros u u' Hu; eapply teq_of;
      [apply HB; eapply stmn_of; [exact Hu | size_le] | size_le].
  - apply (teqn_of _ _ _ HA); size_le.
  - intros u u' Hu; eapply teqn_of;
      [apply HB; eapply sty_of; [exact Hu | size_le] | size_le].
Qed.

Lemma teq_path A a0 a1 A' a0' a1' :
  teq (TPath A a0 a1) (TPath A' a0' a1') <->
  (forall z, teq (ty_dsubst1 (bdim z) A) (ty_dsubst1 (bdim z) A')) /\
  sty (ty_dsubst1 d0 A) a0 a0' /\ sty (ty_dsubst1 d1 A) a1 a1'.
Proof.
  unfold teq at 1; cbn [ty_size teqn].
  split; intros (HA & H0 & H1); (split; [| split]).
  - intros z; apply (teq_of _ _ _ (HA z)); size_le.
  - apply (sty_of _ _ _ _ H0); size_le.
  - apply (sty_of _ _ _ _ H1); size_le.
  - intros z; apply (teqn_of _ _ _ (HA z)); size_le.
  - apply (stmn_of _ _ _ _ H0); size_le.
  - apply (stmn_of _ _ _ _ H1); size_le.
Qed.

Lemma sty_bool t t' :
  sty TBool t t' <-> exists c, is_bool c /\ whsteps t c /\ whsteps t' c.
Proof. reflexivity. Qed.

Lemma sty_pi A B t t' :
  sty (TPi A B) t t' <->
  forall u u', sty A u u' -> sty (ty_subst1 u B) (app t u) (app t' u').
Proof.
  unfold sty at 1; cbn [ty_size stmn].
  split; intros H u u' Hu.
  - eapply sty_of;
      [apply H; eapply stmn_of; [exact Hu | size_le] | size_le].
  - eapply stmn_of;
      [apply H; eapply sty_of; [exact Hu | size_le] | size_le].
Qed.

Lemma sty_sigma A B t t' :
  sty (TSigma A B) t t' <->
  sty A (fst t) (fst t') /\
  forall u, sty A u (fst t) -> sty (ty_subst1 u B) (snd t) (snd t').
Proof.
  unfold sty at 1; cbn [ty_size stmn].
  split; intros [H1 H2]; split.
  - apply (sty_of _ _ _ _ H1); size_le.
  - intros u Hu; eapply sty_of;
      [apply H2; eapply stmn_of; [exact Hu | size_le] | size_le].
  - apply (stmn_of _ _ _ _ H1); size_le.
  - intros u Hu; eapply stmn_of;
      [apply H2; eapply sty_of; [exact Hu | size_le] | size_le].
Qed.

Lemma sty_path A a0 a1 t t' :
  sty (TPath A a0 a1) t t' <->
  sty (ty_dsubst1 d0 A) (papp t d0) a0 /\ sty (ty_dsubst1 d0 A) (papp t' d0) a0 /\
  sty (ty_dsubst1 d1 A) (papp t d1) a1 /\ sty (ty_dsubst1 d1 A) (papp t' d1) a1.
Proof.
  unfold sty at 1; cbn [ty_size stmn].
  split; intros (H1 & H2 & H3 & H4); repeat split;
    first [ apply (sty_of _ _ _ _ H1) | apply (sty_of _ _ _ _ H2)
          | apply (sty_of _ _ _ _ H3) | apply (sty_of _ _ _ _ H4)
          | apply (stmn_of _ _ _ _ H1) | apply (stmn_of _ _ _ _ H2)
          | apply (stmn_of _ _ _ _ H3) | apply (stmn_of _ _ _ _ H4) ]; size_le.
Qed.

(** Equal types have the same head. *)
Definition same_head (A A' : ty) : Prop :=
  match A, A' with
  | TBool, TBool | TPi _ _, TPi _ _ | TSigma _ _, TSigma _ _
  | TPath _ _ _, TPath _ _ _ => True
  | _, _ => False
  end.

Lemma teq_head A A' : teq A A' -> same_head A A'.
Proof. unfold teq; destruct A, A'; cbn; tauto. Qed.

(** * Examples *)

Example sty_true : sty TBool ttrue ttrue.
Proof. exists ttrue; repeat split; [now left | apply whs_refl..]. Qed.

(** [true] and [false] are not equal in the model. *)
Example sty_true_false : ~ sty TBool ttrue tfalse.
Proof.
  intros (c & Hc & H1 & H2).
  assert (E1 := whsteps_nf_unique _ _ _ (whs_refl _) H1 whnf_true).
  assert (E2 := whsteps_nf_unique _ _ _ (whs_refl _) H2 whnf_false).
  destruct Hc as [-> | ->]; [discriminate E2 | discriminate E1];
    auto using whnf_true, whnf_false.
Qed.

