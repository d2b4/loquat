(** Type safety of the λ-calculus with a cost monad: pure reduction
    preserves types and makes progress, and executing a computation one
    step counts no more steps than its bound, leaves a computation
    whose bound is reduced by the count, and is possible until the
    computation returns a value.

    Source: Written here, following Pierce, Types and Programming
    Languages, first edition (2002), theorems 9.3.5 and 9.3.9 (cited
    from memory), in the syntactic style of Wright and Felleisen (A
    Syntactic Approach to Type Soundness, Information and Computation
    115(1), 1994, cited from memory, without locator), with the bound on
    ticks of the annotated monad of Danielsson (Lightweight Semiformal
    Time Complexity Analysis for Purely Functional Data Structures, POPL
    2008, author's version, §3, p. 3, and §9.3, p. 8). §9.3 bounds the
    reductions of a whole call-by-need evaluation, amortised over the
    credit of a heap; here one step of execution counts only the
    [tick]s it runs, pure reduction being free and call-by-value, with
    no heap, as `Bound.v` says in full.

    System: Cost. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.Cost Require Import Syntax Typing Substitution.
Import ListNotations.

Implicit Types (G : ctx) (t u v : tm).

(** * Generation lemmas *)

(** Each inverts the matching rule, through any number of uses of
    [T_sub]. *)
Lemma lam_inv G A0 t T :
  has_type G (lam A0 t) T -> exists B, T = TArr A0 B /\ has_type (A0 :: G) t B.
Proof.
  intros H. remember (lam A0 t) as s eqn:E. revert A0 t E.
  induction H; intros A0 t0 E; try discriminate E.
  - injection E as -> ->. eauto.
  - destruct (IHhas_type _ _ E) as [B [Heq _]]. discriminate Heq.
Qed.

Lemma bool_inv G t T : has_type G t T -> t = tru \/ t = fls -> T = TBool.
Proof.
  induction 1; intros [E | E]; try discriminate E; try reflexivity;
    discriminate (IHhas_type (or_introl E)) ||
    discriminate (IHhas_type (or_intror E)).
Qed.

Lemma ret_inv G t T :
  has_type G (ret t) T -> exists p A, T = TM p A /\ has_type G t A.
Proof.
  intros H. remember (ret t) as s eqn:E. revert t E.
  induction H; intros t0 E; try discriminate E.
  - injection E as ->. eauto.
  - destruct (IHhas_type _ E) as [p [A0 [Heq Ht]]].
    injection Heq as -> ->. eauto.
Qed.

Lemma bind_inv G A t u T :
  has_type G (bind A t u) T -> exists p m n B, T = TM p B /\ m + n <= p /\
    has_type G t (TM m A) /\ has_type (A :: G) u (TM n B).
Proof.
  intros H. remember (bind A t u) as s eqn:E. revert t u E.
  induction H; intros t0 u0 E; try discriminate E.
  - injection E as -> -> ->. exists (m + n), m, n, B. auto.
  - destruct (IHhas_type _ _ E) as (p & m' & n' & B & Heq & Hle & Ht & Hu).
    injection Heq as <- <-. exists n, m', n', A0. repeat split; auto. lia.
Qed.

Lemma tick_inv G t T :
  has_type G (tick t) T -> exists p n A, T = TM p A /\ S n <= p /\
    has_type G t (TM n A).
Proof.
  intros H. remember (tick t) as s eqn:E. revert t E.
  induction H; intros t0 E; try discriminate E.
  - injection E as ->. exists (S n), n, A. auto.
  - destruct (IHhas_type _ E) as (p & n' & A' & Heq & Hle & Ht).
    injection Heq as <- <-. exists n, n', A. repeat split; auto. lia.
Qed.

(** * Preservation *)

Theorem preservation G t t' T :
  has_type G t T -> step t t' -> has_type G t' T.
Proof.
  intros H. revert t'.
  induction H; intros t' Hs; try solve [eapply T_sub; eauto];
    inversion Hs; subst; try (econstructor; eauto; fail); try assumption.
  apply lam_inv in H as [B' [E Hb]]. injection E as -> ->.
  eapply typing_subst1; eauto.
Qed.

(** Executing one step counts at most the bound, and reduces it by the
    count. *)
Theorem exec_preservation G t t' k n A :
  has_type G t (TM n A) -> exec k t t' ->
  k <= n /\ has_type G t' (TM (n - k) A).
Proof.
  intros Ht He. revert n A Ht.
  induction He as [t t' Hs | v A1 u Hv | k A1 t t' u He IH | t]; intros n0 A0 Ht.
  - split; [lia |]. rewrite Nat.sub_0_r. eapply preservation; eauto.
  - apply bind_inv in Ht as (p & m & n & B & E & Hle & Ht & Hu).
    injection E as -> ->. apply ret_inv in Ht as (p' & A' & E' & Hv').
    injection E' as -> ->. split; [lia |]. rewrite Nat.sub_0_r.
    eapply T_sub; [eapply typing_subst1; eauto | lia].
  - apply bind_inv in Ht as (p & m & n & B & E & Hle & Ht & Hu).
    injection E as -> ->. destruct (IH _ _ Ht) as [Hk Ht'].
    split; [lia |]. eapply T_sub; [eapply T_bind; eauto | lia].
  - apply tick_inv in Ht as (p & n & A & E & Hle & Ht).
    injection E as -> ->. split; [lia |]. eapply T_sub; [exact Ht | lia].
Qed.

(** * Progress *)

Lemma canonical_arr t A B :
  has_type [] t (TArr A B) -> value t -> exists t0, t = lam A t0.
Proof.
  intros Ht Hv. destruct Hv;
    try (apply lam_inv in Ht as [? [E _]]; injection E as ->; eauto; fail);
    try (apply bool_inv in Ht; [discriminate | auto]).
  - apply ret_inv in Ht as (? & ? & E & _). discriminate.
  - apply bind_inv in Ht as (? & ? & ? & ? & E & _). discriminate.
  - apply tick_inv in Ht as (? & ? & ? & E & _). discriminate.
Qed.

Lemma canonical_bool t : has_type [] t TBool -> value t -> t = tru \/ t = fls.
Proof.
  intros Ht Hv. destruct Hv; auto.
  - apply lam_inv in Ht as [? [E _]]. discriminate.
  - apply ret_inv in Ht as (? & ? & E & _). discriminate.
  - apply bind_inv in Ht as (? & ? & ? & ? & E & _). discriminate.
  - apply tick_inv in Ht as (? & ? & ? & E & _). discriminate.
Qed.

Theorem progress t T : has_type [] t T -> value t \/ exists t', step t t'.
Proof.
  remember (@nil ty) as G eqn:HG.
  induction 1; subst; try (left; constructor; fail).
  - destruct x; discriminate.
  - right. destruct (IHhas_type1 eq_refl) as [Hv1 | [t' Hs1]].
    + destruct (IHhas_type2 eq_refl) as [Hv2 | [u' Hs2]].
      * destruct (canonical_arr _ _ _ H Hv1) as [t0 ->].
        eexists; apply S_beta; assumption.
      * eexists; apply S_app2; eassumption.
    + eexists; apply S_app1; eassumption.
  - right. destruct (IHhas_type1 eq_refl) as [Hv | [c' Hs]].
    + destruct (canonical_bool _ H Hv) as [-> | ->]; eexists; constructor.
    + eexists; apply S_ite; eassumption.
  - destruct (IHhas_type eq_refl) as [Hv | [t' Hs]].
    + left; constructor; assumption.
    + right; eexists; apply S_ret; eassumption.
  - apply IHhas_type; reflexivity.
Qed.

(** A closed computation either has returned a value or can execute. *)
Theorem exec_progress t : forall n A, has_type [] t (TM n A) ->
  (exists v, t = ret v /\ value v) \/ exists k t', exec k t t'.
Proof.
  induction t as [| | | | | | | C t1 IHt1 t2 IHt2 |]; intros n0 A0 Ht;
    (destruct (progress _ _ Ht) as [Hv | [t' Hs]];
     [| right; exists 0, t'; now apply E_pure]);
    try (inversion Hv; fail).
  - apply lam_inv in Ht as [? [E _]]. discriminate.
  - apply bool_inv in Ht; [discriminate | auto].
  - apply bool_inv in Ht; [discriminate | auto].
  - inversion Hv; subst. left; eauto.
  - right. apply bind_inv in Ht as (p & m & n' & B & _ & _ & Ht & _).
    destruct (IHt1 _ _ Ht) as [[v [-> Hval]] | [k [t' He]]].
    + exists 0, (subst1 v t2). now apply E_bind_ret.
    + exists k, (bind C t' t2). now apply E_bind.
  - right. exists 1, t. apply E_tick.
Qed.

(** * Type safety *)

Theorem type_safety t t' k n A :
  has_type [] t (TM n A) -> execs k t t' ->
  (exists v, t' = ret v /\ value v) \/ exists k' t'', exec k' t' t''.
Proof.
  intros Ht Hs. revert n Ht.
  induction Hs as [t | k k' t t' t'' He Hs IH]; intros n Ht.
  - eapply exec_progress; eauto.
  - destruct (exec_preservation _ _ _ _ _ _ Ht He) as [_ Ht'].
    eapply IH; eauto.
Qed.
