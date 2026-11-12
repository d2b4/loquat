(** A model of C2 in terms without variables of terms: the size of
    types, and equality of such types and of such terms at a type, by
    recursion on a bound of the sizes. Dimension variables may occur
    free; a cofibration holds when it holds of them as they stand
    ([sat dvar]). ModelUnfold.v has the equations that unfold the
    relations.

    Source: Written here, following C1c's Model.v (CartesianPiSigma),
    whose relations this file extends with Glue types, and through it
    Huber, Canonicity for Cubical Type Theory, arXiv 1607.04156v2, §3
    (pp. 6–8), whose rules Gl-C and Gl-E (p. 7) force a Glue type and
    an equality of Glue types whose cofibration is not 1, and whose
    reduction of a Glue type whose cofibration is 1 to its partial type
    (§2, p. 3) the reading of faces below follows. Departures, besides
    C1c's (terms related by the untyped reduction of
    [ModelReduction.v], by recursion on a bound that [teqn_fuel] and
    [stmn_fuel] show irrelevant):
    - Unlike C1c's, the relations are not only at the points 0 and 1:
      dimension variables may occur free, and path types and their
      elements are compared at every dimension. With Glue, a line of
      types is not determined by its ends (the backlog's finding of
      2026-10-22), so the composition of the next parts compares
      lines with their variable free.
    - Two Glue types off their cofibrations are equal when their bases
      are, their cofibrations hold after the same substitutions of
      dimensions, and after each substitution where they hold, their
      partial types, their equivalence types and their equivalences
      are equal. Huber's rule Gl-E (p. 7) has one cofibration on both
      sides, asks the bases equal after every substitution, and asks
      the Glue types themselves equal where the cofibration holds,
      which is their partial types' equality here, as a Glue type
      there is read as its partial type. The relations are not Kripke
      as Huber's are, as quantifying over substitutions is left to the
      lines and the closing of the next parts.
    - The domain of a Π type asks for arguments related, and two Π
      types for domains equal, after every substitution of dimensions
      ([ksty], [kteq]), as all of Huber's relations do; the other
      clauses stay at the instance. Kan composition in a Π type
      relates [fill], whose base is shifted past the line's variable,
      and an argument related only at the instance need not stay
      related under the shift, since reduction is not stable under
      substitutions ([WH_com_bool] asks a cofibration to fail).
    - A Glue type whose cofibration holds, decided by C1a's
      [decide []], is read as its partial type, on either side of an
      equality of types, and keeps its base equal to itself and its
      equivalence equal to itself at [equiv T B]: the composition of
      Glue types ([com_glue]) uses both where the cofibration holds at
      one end of the line only. The bound of [teqn] is therefore the
      sum of the two sides' sizes, and a Glue type's size exceeds that
      of its equivalence type ([ty_msize_equiv]).
    - Two terms are equal at a Glue type whose cofibration fails when
      both reduce to [glue]s off their cofibrations whose bases are
      equal at the base type, as two booleans are when both reduce to
      one of [true] and [false], at the instance only. Huber's cases
      Gl-C (p. 8) ask instead that the terms be related at the Glue
      type after every substitution where its cofibration holds, and
      their [unglue]s equal after every substitution, for one term
      along every equivalence forced equal to the type's.
    The size [ty_msize] is not NormalForms.v's [ty_size], which the
    open computability uses: a Glue type's must exceed its equivalence
    type's. NormalForms.v is required, not imported, for its
    [is_bool], so that its [ty_size] stays out of scope.

    System: CartesianGlue. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Export Valuations.
From Loquat.CartesianInterval Require Decision InstanceLaws.
From Loquat.CartesianGlue Require Export ModelReduction SubstLaws.
From Loquat.CartesianGlue Require NormalForms.
Import ListNotations.

(** * The size of a type *)

Fixpoint ty_msize (A : ty) : nat :=
  match A with
  | TBool => 1
  | TPi A B | TSigma A B => S (ty_msize A + ty_msize B)
  | TPath A _ _ => S (ty_msize A)
  | TGlue _ T _ B => S (4 * ty_msize T + 5 * ty_msize B + 12)
  end.

Lemma ty_msize_pos A : 0 < ty_msize A.
Proof. destruct A; simpl; lia. Qed.

Lemma ty_msize_dsubst sigma A : ty_msize (ty_dsubst sigma A) = ty_msize A.
Proof. revert sigma; induction A; intros sigma; simpl; auto; now rewrite IHA1, IHA2. Qed.

Lemma ty_msize_subst tau A : ty_msize (ty_subst tau A) = ty_msize A.
Proof. revert tau; induction A; intros tau; simpl; auto; now rewrite IHA1, IHA2. Qed.

Lemma ty_msize_ren xi A : ty_msize (ty_ren xi A) = ty_msize A.
Proof. revert xi; induction A; intros xi; simpl; auto; now rewrite IHA1, IHA2. Qed.

Lemma ty_msize_dsubst1 r A : ty_msize (ty_dsubst1 r A) = ty_msize A.
Proof. apply ty_msize_dsubst. Qed.

Lemma ty_msize_subst1 u A : ty_msize (ty_subst1 u A) = ty_msize A.
Proof. apply ty_msize_subst. Qed.

Lemma ty_msize_equiv T B : ty_msize (equiv T B) = 4 * ty_msize T + 5 * ty_msize B + 12.
Proof.
  unfold equiv, contractible, hfiber, ty_dshift.
  repeat progress (cbn [ty_msize]; rewrite ?ty_msize_ren, ?ty_msize_dsubst); lia.
Qed.

Lemma ty_msize_ind (P : ty -> Prop) :
  (forall A, (forall B, ty_msize B < ty_msize A -> P B) -> P A) ->
  forall A, P A.
Proof.
  intros H A; remember (ty_msize A) as n eqn:E; revert A E.
  induction n as [n IH] using lt_wf_ind; intros A ->.
  apply H; intros B HB; exact (IH _ HB B eq_refl).
Qed.

(** * Faces *)

(** A Glue type whose cofibration holds, by its partial type, its
    equivalence and its base. *)
Definition face (A : ty) : option (ty * tm * ty) :=
  match A with
  | TGlue a T f B => if Decision.decide [] a then Some (T, f, B) else None
  | _ => None
  end.

Lemma face_glue a T f B : sat dvar a -> face (TGlue a T f B) = Some (T, f, B).
Proof. intros Ha; cbn [face]; now rewrite (proj2 (InstanceLaws.decide_nil a) Ha). Qed.

Lemma face_glue_off a T f B : ~ sat dvar a -> face (TGlue a T f B) = None.
Proof.
  intros Ha; cbn [face]; destruct (Decision.decide [] a) eqn:E; [| reflexivity].
  exact (False_ind _ (Ha (proj1 (InstanceLaws.decide_nil a) E))).
Qed.

Lemma face_size A T f B :
  face A = Some (T, f, B) ->
  ty_msize (equiv T B) < ty_msize A /\ ty_msize T < ty_msize A /\ ty_msize B + ty_msize B < ty_msize A.
Proof.
  destruct A as [| | | | a T' f' B']; cbn [face]; try discriminate.
  destruct (Decision.decide [] a); [| discriminate].
  intros E; injection E as -> -> ->; rewrite ty_msize_equiv; cbn [ty_msize]; lia.
Qed.

(** * The relations *)

(** [glue_red t u]: [t] reduces to a [glue] off its cofibration, with
    base [u]. *)
Definition glue_red (t u : tm) : Prop :=
  exists a t0, ~ sat dvar a /\ whsteps t (glue a t0 u).

(** [stmn n A t t'], for [n] at least the size of [A]. *)
Fixpoint stmn (n : nat) (A : ty) (t t' : tm) {struct n} : Prop :=
  match n with
  | 0 => False
  | S n =>
      match A with
      | TBool => exists c, ConstSystems.is_bool c /\ whsteps t c /\ whsteps t' c
      | TPi A B =>
          forall u u', (forall sigma, stmn n (ty_dsubst sigma A) (tm_dsubst sigma u) (tm_dsubst sigma u')) ->
            stmn n (ty_subst1 u B) (app t u) (app t' u')
      | TSigma A B =>
          stmn n A (fst t) (fst t') /\
          forall u, stmn n A u (fst t) -> stmn n (ty_subst1 u B) (snd t) (snd t')
      | TPath A a0 a1 =>
          (forall r, stmn n (ty_dsubst1 r A) (papp t r) (papp t' r)) /\
          stmn n (ty_dsubst1 d0 A) (papp t d0) a0 /\
          stmn n (ty_dsubst1 d0 A) (papp t' d0) a0 /\
          stmn n (ty_dsubst1 d1 A) (papp t d1) a1 /\
          stmn n (ty_dsubst1 d1 A) (papp t' d1) a1
      | TGlue a T f B =>
          if Decision.decide [] a then stmn n T t t'
          else exists u u', glue_red t u /\ glue_red t' u' /\ stmn n B u u'
      end
  end.

(** [teqn n A A'], for [n] at least the sum of the sizes of [A] and
    [A']. A face is read on the left first. *)
Fixpoint teqn (n : nat) (A A' : ty) {struct n} : Prop :=
  match n with
  | 0 => False
  | S n =>
      match face A, face A' with
      | Some (T, f, B), _ => teqn n B B /\ stmn n (equiv T B) f f /\ teqn n T A'
      | None, Some (T', f', B') => teqn n B' B' /\ stmn n (equiv T' B') f' f' /\ teqn n A T'
      | None, None =>
          match A, A' with
          | TBool, TBool => True
          | TPi A B, TPi A' B' =>
              (forall sigma, teqn n (ty_dsubst sigma A) (ty_dsubst sigma A')) /\
              forall u u', (forall sigma, stmn n (ty_dsubst sigma A) (tm_dsubst sigma u) (tm_dsubst sigma u')) ->
                teqn n (ty_subst1 u B) (ty_subst1 u' B')
          | TSigma A B, TSigma A' B' =>
              teqn n A A' /\
              forall u u', stmn n A u u' -> teqn n (ty_subst1 u B) (ty_subst1 u' B')
          | TPath A a0 a1, TPath A' a0' a1' =>
              (forall r, teqn n (ty_dsubst1 r A) (ty_dsubst1 r A')) /\
              stmn n (ty_dsubst1 d0 A) a0 a0' /\ stmn n (ty_dsubst1 d1 A) a1 a1'
          | TGlue a T f B, TGlue a' T' f' B' =>
              teqn n B B' /\
              (forall tau, sat dvar (csubst tau a) <-> sat dvar (csubst tau a')) /\
              forall tau, sat dvar (csubst tau a) ->
                teqn n (ty_dsubst tau T) (ty_dsubst tau T') /\
                teqn n (equiv (ty_dsubst tau T) (ty_dsubst tau B))
                  (equiv (ty_dsubst tau T') (ty_dsubst tau B')) /\
                stmn n (equiv (ty_dsubst tau T) (ty_dsubst tau B)) (tm_dsubst tau f) (tm_dsubst tau f')
          | _, _ => False
          end
      end
  end.

Lemma stmn_fuel n : forall m A, ty_msize A <= n -> ty_msize A <= m ->
  forall t t', stmn n A t t' <-> stmn m A t t'.
Proof.
  induction n as [| n IH]; intros [| m] A Hn Hm;
    try (pose proof (ty_msize_pos A); lia).
  destruct A as [| A B | A B | A a0 a1 | a T f B]; cbn [ty_msize] in Hn, Hm;
    intros t t'; cbn [stmn].
  - reflexivity.
  - assert (IA : forall sigma u u', stmn n (ty_dsubst sigma A) u u' <-> stmn m (ty_dsubst sigma A) u u')
      by (intros sigma; apply IH; rewrite ty_msize_dsubst; lia).
    assert (IB : forall u t t', stmn n (ty_subst1 u B) t t' <-> stmn m (ty_subst1 u B) t t')
      by (intros u; apply IH; rewrite ty_msize_subst1; lia).
    setoid_rewrite IA; setoid_rewrite IB; reflexivity.
  - assert (IA := IH m A ltac:(lia) ltac:(lia)).
    assert (IB : forall u t t', stmn n (ty_subst1 u B) t t' <-> stmn m (ty_subst1 u B) t t')
      by (intros u; apply IH; rewrite ty_msize_subst1; lia).
    setoid_rewrite IA; setoid_rewrite IB; reflexivity.
  - assert (IZ : forall r t t', stmn n (ty_dsubst1 r A) t t' <-> stmn m (ty_dsubst1 r A) t t')
      by (intros r; apply IH; rewrite ty_msize_dsubst1; lia).
    setoid_rewrite IZ; reflexivity.
  - destruct (Decision.decide [] a); [apply IH; lia |].
    setoid_rewrite (IH m B ltac:(lia) ltac:(lia)); reflexivity.
Qed.

Lemma teqn_fuel n : forall m A A', ty_msize A + ty_msize A' <= n ->
  ty_msize A + ty_msize A' <= m -> teqn n A A' <-> teqn m A A'.
Proof.
  induction n as [| n IH]; intros [| m] A A' Hn Hm;
    try (pose proof (ty_msize_pos A); lia).
  cbn [teqn]; destruct (face A) as [[[T f] B] |] eqn:EA.
  { destruct (face_size _ _ _ _ EA) as (H1 & H2 & H3).
    rewrite (IH m B B), (stmn_fuel n m (equiv T B)), (IH m T A') by lia; reflexivity. }
  destruct (face A') as [[[T' f'] B'] |] eqn:EA'.
  { destruct (face_size _ _ _ _ EA') as (H1 & H2 & H3).
    rewrite (IH m B' B'), (stmn_fuel n m (equiv T' B')), (IH m A T') by lia; reflexivity. }
  destruct A as [| A B | A B | A a0 a1 | a T f B], A' as [| A' B' | A' B' | A' a0' a1' | a' T' f' B'];
    cbn [ty_msize] in Hn, Hm; try reflexivity.
  - assert (SA : forall sigma u u', stmn n (ty_dsubst sigma A) u u' <-> stmn m (ty_dsubst sigma A) u u')
      by (intros sigma; apply stmn_fuel; rewrite ty_msize_dsubst; lia).
    assert (IA : forall sigma, teqn n (ty_dsubst sigma A) (ty_dsubst sigma A')
                               <-> teqn m (ty_dsubst sigma A) (ty_dsubst sigma A'))
      by (intros sigma; apply IH; rewrite !ty_msize_dsubst; lia).
    assert (IB : forall u u', teqn n (ty_subst1 u B) (ty_subst1 u' B')
                              <-> teqn m (ty_subst1 u B) (ty_subst1 u' B'))
      by (intros u u'; apply IH; rewrite !ty_msize_subst1; lia).
    setoid_rewrite IA; setoid_rewrite SA; setoid_rewrite IB; reflexivity.
  - assert (SA : forall u u', stmn n A u u' <-> stmn m A u u') by (apply stmn_fuel; lia).
    assert (IB : forall u u', teqn n (ty_subst1 u B) (ty_subst1 u' B')
                              <-> teqn m (ty_subst1 u B) (ty_subst1 u' B'))
      by (intros u u'; apply IH; rewrite !ty_msize_subst1; lia).
    rewrite (IH m A A') by lia; setoid_rewrite SA; setoid_rewrite IB; reflexivity.
  - assert (IZ : forall r, teqn n (ty_dsubst1 r A) (ty_dsubst1 r A')
                           <-> teqn m (ty_dsubst1 r A) (ty_dsubst1 r A'))
      by (intros r; apply IH; rewrite !ty_msize_dsubst1; lia).
    setoid_rewrite IZ.
    rewrite (stmn_fuel n m (ty_dsubst1 d0 A)), (stmn_fuel n m (ty_dsubst1 d1 A))
      by (rewrite ty_msize_dsubst1; lia).
    reflexivity.
  - rewrite (IH m B B') by lia.
    assert (I1 : forall tau, teqn n (ty_dsubst tau T) (ty_dsubst tau T')
                             <-> teqn m (ty_dsubst tau T) (ty_dsubst tau T'))
      by (intros tau; apply IH; rewrite !ty_msize_dsubst; lia).
    assert (I2 : forall tau,
      teqn n (equiv (ty_dsubst tau T) (ty_dsubst tau B)) (equiv (ty_dsubst tau T') (ty_dsubst tau B'))
      <-> teqn m (equiv (ty_dsubst tau T) (ty_dsubst tau B)) (equiv (ty_dsubst tau T') (ty_dsubst tau B')))
      by (intros tau; apply IH; rewrite !ty_msize_equiv, !ty_msize_dsubst; lia).
    assert (I3 : forall tau u u',
      stmn n (equiv (ty_dsubst tau T) (ty_dsubst tau B)) u u'
      <-> stmn m (equiv (ty_dsubst tau T) (ty_dsubst tau B)) u u')
      by (intros tau; apply stmn_fuel; rewrite ty_msize_equiv, !ty_msize_dsubst; lia).
    setoid_rewrite I1; setoid_rewrite I2; setoid_rewrite I3; reflexivity.
Qed.

(** Equality of closed types, and of closed terms at a type. *)
Definition teq (A A' : ty) : Prop := teqn (ty_msize A + ty_msize A') A A'.
Definition sty (A : ty) (t t' : tm) : Prop := stmn (ty_msize A) A t t'.

(** The relations after every substitution of dimensions, which the
    domain of a Π type asks. *)
Definition kteq (A A' : ty) : Prop := forall sigma, teq (ty_dsubst sigma A) (ty_dsubst sigma A').
Definition ksty (A : ty) (t t' : tm) : Prop :=
  forall sigma, sty (ty_dsubst sigma A) (tm_dsubst sigma t) (tm_dsubst sigma t').

Lemma teqn_of n A A' : teq A A' -> ty_msize A + ty_msize A' <= n -> teqn n A A'.
Proof. intros H Hn; exact (proj1 (teqn_fuel _ n A A' (le_n _) Hn) H). Qed.

Lemma teq_of n A A' : teqn n A A' -> ty_msize A + ty_msize A' <= n -> teq A A'.
Proof. intros H Hn; exact (proj2 (teqn_fuel _ n A A' (le_n _) Hn) H). Qed.

Lemma stmn_of n A t t' : sty A t t' -> ty_msize A <= n -> stmn n A t t'.
Proof. intros H Hn; exact (proj1 (stmn_fuel _ n A (le_n _) Hn t t') H). Qed.

Lemma sty_of n A t t' : stmn n A t t' -> ty_msize A <= n -> sty A t t'.
Proof. intros H Hn; exact (proj2 (stmn_fuel _ n A (le_n _) Hn t t') H). Qed.

(** The bound of [teq] is a successor. *)
Lemma teq_unfold A A' :
  teq A A' <-> exists n, ty_msize A + ty_msize A' = S n /\ teqn (S n) A A'.
Proof.
  unfold teq; destruct (ty_msize A + ty_msize A') as [| n] eqn:E;
    [pose proof (ty_msize_pos A); lia |].
  split; [intros H; exists n; split; [reflexivity | exact H] |].
  intros (m & Em & H); injection Em as <-; exact H.
Qed.
