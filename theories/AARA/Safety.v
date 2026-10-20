(** Type safety with resources for amortized resource analysis: a step
    that costs [n] is paid for by the bound, which goes down by [n], and
    a closed well-typed term is a value or can step.

    Source: Written here. The statement is the soundness theorem of
    Hofmann and Jost (Static Prediction of Heap Space Usage for
    First-Order Functional Programs, POPL 2003, cited from memory,
    without locator) and of Hoffmann, Aehlig and Hofmann (Multivariate
    Amortized Resource Analysis, POPL 2011, preprint of 2010-11-08, §6,
    Theorem 1, p. 10), proved here syntactically for a small-step
    semantics, in the style of Wright and Felleisen (A Syntactic
    Approach to Type Soundness, Information and Computation 115(1),
    1994, cited from memory, without locator), rather than by their
    induction on a big-step evaluation.

    System: AARA. Layer: syntactic metatheory.
    Dependencies: AARA.Syntax, AARA.Typing, AARA.Contexts,
    AARA.Substitution, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.AARA Require Import Syntax Typing Contexts Substitution.
Import ListNotations.

Section Safety.
Variable sig : nat -> fdecl.
Local Notation has_type := (has_type sig).
Local Notation step := (step sig).
Local Notation steps := (steps sig).

(** * Generation lemmas and canonical forms *)

Lemma pair_inv v w A B q : has_type [] (pair v w) (TPair A B) q ->
  exists q1 q2, q1 + q2 <= q /\ has_type [] v A q1 /\ has_type [] w B q2.
Proof.
  intros H. remember (pair v w) as s eqn:E. remember (TPair A B) as T eqn:ET.
  remember ([] : ctx) as G eqn:HG.
  induction H; try discriminate; subst.
  - injection E as -> ->. injection ET as -> ->.
    destruct (split_nil _ _ H) as [-> ->]. exists q1, q2. auto.
  - destruct (IHhas_type eq_refl eq_refl eq_refl) as (q1 & q2 & Hq & H1 & H2).
    exists q1, q2. split; [lia | auto].
Qed.

Lemma cons_inv v w p A q : has_type [] (cons v w) (TList p A) q ->
  exists q1 q2, q1 + q2 + p <= q /\ has_type [] v A q1 /\
    has_type [] w (TList p A) q2.
Proof.
  intros H. remember (cons v w) as s eqn:E. remember (TList p A) as T eqn:ET.
  remember ([] : ctx) as G eqn:HG.
  induction H; try discriminate; subst.
  - injection E as -> ->. injection ET as -> ->.
    destruct (split_nil _ _ H) as [-> ->]. exists q1, q2. auto.
  - destruct (IHhas_type eq_refl eq_refl eq_refl) as (q1 & q2 & Hq & H1 & H2).
    exists q1, q2. split; [lia | auto].
Qed.

Ltac canonical T :=
  intros H Hv; remember T as T0 eqn:ET;
  induction H; try discriminate; subst; inversion Hv; subst; eauto.

Lemma canonical_bool G t q :
  has_type G t TBool q -> value t -> t = tt \/ t = ff.
Proof. canonical TBool. Qed.

Lemma canonical_pair G t A B q : has_type G t (TPair A B) q -> value t ->
  exists v w, t = pair v w /\ value v /\ value w.
Proof. canonical (TPair A B). Qed.

Lemma canonical_list G t p A q : has_type G t (TList p A) q -> value t ->
  t = nil \/ exists v w, t = cons v w /\ value v /\ value w.
Proof. canonical (TList p A). right; eauto. Qed.

(** * Preservation *)

Ltac step_ih IH :=
  match goal with H : step _ _ _ |- _ =>
    let Hn := fresh "Hn" in let Ht' := fresh "Ht'" in
    destruct (IH eq_refl _ _ H) as [Hn Ht'] end.

Theorem preservation t t' A q n : sig_ok sig ->
  has_type [] t A q -> step n t t' -> n <= q /\ has_type [] t' A (q - n).
Proof.
  intros Hsig Ht. remember ([] : ctx) as G eqn:HG. revert n t'.
  induction Ht as [G x A Hx | G | G | G | G G1 G2 A B t u q1 q2 Hs Ht IHt Hu IHu
                 | G p A | G G1 G2 p A t u q1 q2 Hs Ht IHt Hu IHu
                 | G G1 G2 B c t e q1 q2 Hs Hc IHc Ht IHt He IHe
                 | G G1 G2 A B C t u q1 q2 Hs Ht IHt Hu IHu
                 | G G1 G2 p A C t u v q1 q2 Hs Ht IHt Hu IHu Hv IHv
                 | G G1 G2 A B t u q1 q2 Hs Ht IHt Hu IHu
                 | G f t q Ht IHt | G n | G t A q q' Ht IHt Hle];
    intros n0 t0 Hst; subst;
    try (destruct (split_nil _ _ Hs) as [-> ->]).
  - destruct x; discriminate.
  - inversion Hst.
  - inversion Hst.
  - inversion Hst.
  - inversion Hst; subst.
    + step_ih IHt. split; [lia |].
      eapply T_sub; [eapply T_pair; [constructor | exact Ht' | exact Hu] | lia].
    + step_ih IHu. split; [lia |].
      eapply T_sub; [eapply T_pair; [constructor | exact Ht | exact Ht'] | lia].
  - inversion Hst.
  - inversion Hst; subst.
    + step_ih IHt. split; [lia |].
      eapply T_sub; [eapply T_cons; [constructor | exact Ht' | exact Hu] | lia].
    + step_ih IHu. split; [lia |].
      eapply T_sub; [eapply T_cons; [constructor | exact Ht | exact Ht'] | lia].
  - inversion Hst; subst.
    + step_ih IHc. split; [lia |].
      eapply T_sub;
        [eapply T_ite; [constructor | exact Ht' | exact Ht | exact He] | lia].
    + split; [lia | eapply T_sub; [exact Ht | lia]].
    + split; [lia | eapply T_sub; [exact He | lia]].
  - inversion Hst; subst.
    + step_ih IHt. split; [lia |].
      eapply T_sub;
        [eapply T_matchp; [constructor | exact Ht' | exact Hu] | lia].
    + destruct (pair_inv _ _ _ _ _ Ht) as (a & b & Hab & Ha & Hb).
      split; [lia |]. eapply T_sub; [eapply typing_subst1;
        [eapply typing_subst1; [exact Hu | assumption | exact Hb]
        | assumption | exact Ha] | lia].
  - inversion Hst; subst.
    + step_ih IHt. split; [lia |].
      eapply T_sub;
        [eapply T_matchl; [constructor | exact Ht' | exact Hu | exact Hv]
        | lia].
    + split; [lia | eapply T_sub; [exact Hu | lia]].
    + destruct (cons_inv _ _ _ _ _ Ht) as (a & b & Hab & Ha & Hb).
      split; [lia |]. eapply T_sub; [eapply typing_subst1;
        [eapply typing_subst1; [exact Hv | assumption | exact Hb]
        | assumption | exact Ha] | lia].
  - inversion Hst; subst.
    + step_ih IHt. split; [lia |].
      eapply T_sub; [eapply T_let; [constructor | exact Ht' | exact Hu] | lia].
    + split; [lia |].
      eapply T_sub; [eapply typing_subst1; [exact Hu | assumption | exact Ht]
        | lia].
  - inversion Hst; subst.
    + step_ih IHt. split; [lia |].
      eapply T_sub; [apply T_call, Ht' | lia].
    + split; [lia |].
      eapply T_sub; [eapply typing_subst1; [apply Hsig | assumption | exact Ht]
        | lia].
  - inversion Hst; subst. split; [lia | eapply T_sub; [constructor | lia]].
  - destruct (IHt eq_refl _ _ Hst) as [Hn Ht'].
    split; [lia | eapply T_sub; [exact Ht' | lia]].
Qed.

(** * Progress *)

Theorem progress t A q :
  has_type [] t A q -> value t \/ exists n t', step n t t'.
Proof.
  intros Ht. remember ([] : ctx) as G eqn:HG.
  induction Ht; subst; try (destruct (split_nil _ _ H) as [-> ->]);
    try (left; constructor; fail).
  - destruct x; discriminate.
  - destruct (IHHt1 eq_refl) as [Hv1 | (n & t' & Hs1)];
      [destruct (IHHt2 eq_refl) as [Hv2 | (n & u' & Hs2)] |].
    + left. now constructor.
    + right. eauto using Typing.step.
    + right. eauto using Typing.step.
  - destruct (IHHt1 eq_refl) as [Hv1 | (n & t' & Hs1)];
      [destruct (IHHt2 eq_refl) as [Hv2 | (n & u' & Hs2)] |].
    + left. now constructor.
    + right. eauto using Typing.step.
    + right. eauto using Typing.step.
  - right. destruct (IHHt1 eq_refl) as [Hv | (n & c' & Hs1)];
      [| eauto using Typing.step].
    destruct (canonical_bool _ _ _ Ht1 Hv) as [-> | ->];
      eauto using Typing.step.
  - right. destruct (IHHt1 eq_refl) as [Hv | (n & t' & Hs1)];
      [| eauto using Typing.step].
    destruct (canonical_pair _ _ _ _ _ Ht1 Hv) as (v & w & -> & Hv1 & Hv2).
    eauto using Typing.step.
  - right. destruct (IHHt1 eq_refl) as [Hv | (n & t' & Hs1)];
      [| eauto using Typing.step].
    destruct (canonical_list _ _ _ _ _ Ht1 Hv)
      as [-> | (v' & w & -> & Hv1 & Hv2)];
      eauto using Typing.step.
  - right. destruct (IHHt1 eq_refl) as [Hv | (n & t' & Hs1)];
      eauto using Typing.step.
  - right. destruct (IHHt eq_refl) as [Hv | (n & t' & Hs1)];
      eauto using Typing.step.
  - right. eauto using Typing.step.
  - apply IHHt. reflexivity.
Qed.

(** * Type safety *)

Theorem type_safety t t' A q n : sig_ok sig ->
  has_type [] t A q -> steps n t t' -> value t' \/ exists m t'', step m t' t''.
Proof.
  intros Hsig Ht Hs. revert q Ht.
  induction Hs as [t | n m t t' t'' Hs1 Hs IH]; intros q Ht.
  - eapply progress; eauto.
  - destruct (preservation _ _ _ _ _ Hsig Ht Hs1) as [_ Ht'].
    eapply IH; eauto.
Qed.

End Safety.
