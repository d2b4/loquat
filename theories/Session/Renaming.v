(** Typing of classical processes is stable under renaming channels,
    and a well-typed process uses exactly the endpoints it holds. A
    renaming is given together with its inverse on the endpoints held,
    so one lemma covers the weakenings, strengthenings and exchanges
    that reduction performs.

    Source: Written here. The renaming lemma restates the exchange of
    Wadler (Propositions as Sessions, JFP 24(2-3), 2014, §3.1, p. 391,
    where order in environments is ignored) for contexts that are
    total functions, where a renaming may also move channels past
    absent ones; the occurrence lemma is the linearity of his typing
    (Fig. 1, p. 391).

    System: Session. Layer: syntactic metatheory.
    Dependencies: Session.Syntax, Session.Typing, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Bool.
From Loquat.Session Require Import Syntax Typing.

(** * Renamings of contexts *)

(** [rn xi zeta G G']: [xi] maps the endpoints of [G] to those of [G'],
    keeping their types, and [zeta] maps them back. *)
Definition rn (xi zeta : nat -> nat) (G G' : ctx) : Prop :=
  (forall x, G x <> None -> zeta (xi x) = x /\ G' (xi x) = G x) /\
  (forall y, G' y <> None -> xi (zeta y) = y /\ G (zeta y) = G' y).

Lemma rn_up xi zeta G G' a : rn xi zeta G G' ->
  rn (up_ren xi) (up_ren zeta) (scons a G) (scons a G').
Proof.
  intros [H1 H2]. split; intros [|n] Hn; simpl in *; auto;
    [destruct (H1 n Hn) | destruct (H2 n Hn)]; split; congruence.
Qed.

Lemma rn_upd xi zeta G G' x a : rn xi zeta G G' -> zeta (xi x) = x ->
  rn xi zeta (upd G x a) (upd G' (xi x) a).
Proof.
  intros [H1 H2] Hx. unfold upd. split.
  - intros y Hy. destruct (Nat.eqb_spec y x) as [E | Hne].
    + subst y. rewrite Nat.eqb_refl. auto.
    + destruct (H1 y Hy) as [Hz Hg].
      destruct (Nat.eqb_spec (xi y) (xi x)) as [E | _]; [congruence | auto].
  - intros y Hy. destruct (Nat.eqb_spec y (xi x)) as [E | Hne].
    + subst y. rewrite Hx, Nat.eqb_refl. auto.
    + destruct (H2 y Hy) as [Hz Hg].
      destruct (Nat.eqb_spec (zeta y) x) as [E | _]; [congruence | auto].
Qed.

Lemma rn_empty xi zeta G G' : rn xi zeta G G' -> empty G -> empty G'.
Proof.
  intros [_ H2] He y. destruct (G' y) eqn:E; [| reflexivity].
  destruct (H2 y ltac:(congruence)) as [_ Hg]. rewrite He in Hg. congruence.
Qed.

Lemma rn_split xi zeta G G' G1 G2 : rn xi zeta G G' -> split G G1 G2 ->
  exists G1' G2', split G' G1' G2' /\ rn xi zeta G1 G1' /\ rn xi zeta G2 G2'.
Proof.
  intros [H1 H2] Hs.
  exists (fun y => match G' y with None => None | Some _ => G1 (zeta y) end),
    (fun y => match G' y with None => None | Some _ => G2 (zeta y) end).
  split; [| split; split].
  - intros y. destruct (G' y) eqn:E; [| auto].
    destruct (H2 y ltac:(congruence)) as [_ Hg]. rewrite E in Hg.
    destruct (Hs (zeta y)) as [[-> ->] | [-> ->]]; auto.
  - intros x Hx. destruct (Hs x) as [[E _] | [E _]]; [| congruence].
    destruct (H1 x ltac:(congruence)) as [Hz Hg].
    rewrite Hg. destruct (G x); [| congruence]. rewrite Hz. auto.
  - intros y Hy. destruct (G' y) eqn:E; [| congruence].
    destruct (H2 y ltac:(congruence)) as [Hz _]. auto.
  - intros x Hx. destruct (Hs x) as [[_ E] | [_ E]]; [congruence |].
    destruct (H1 x ltac:(congruence)) as [Hz Hg].
    rewrite Hg. destruct (G x); [| congruence]. rewrite Hz. auto.
  - intros y Hy. destruct (G' y) eqn:E; [| congruence].
    destruct (H2 y ltac:(congruence)) as [Hz _]. auto.
Qed.

(** Dropping an unused first entry, adding one, and exchanging the
    first two. *)
Lemma rn_pred G G' : G 0 = None -> (forall n, G (S n) = G' n) ->
  rn pred S G G'.
Proof.
  intros H0 E. split; [intros [|n] Hn; [congruence |] | intros y Hy];
    simpl; rewrite ?E; auto.
Qed.

Lemma rn_S G G' : G' 0 = None -> (forall n, G' (S n) = G n) ->
  rn S pred G G'.
Proof.
  intros H0 E. split; [intros x Hx | intros [|n] Hn; [congruence |]];
    simpl; rewrite ?E; auto.
Qed.

Lemma swap_swap x : swap (swap x) = x.
Proof. destruct x as [|[|x]]; reflexivity. Qed.

Lemma rn_swap G G' : (forall n, G' n = G (swap n)) -> rn swap swap G G'.
Proof.
  intros E. split; intros x Hx; rewrite ?E, swap_swap; auto.
Qed.

(** * Renaming *)

Theorem typing_ren G P : proc_ok G P ->
  forall xi zeta G', rn xi zeta G G' -> proc_ok G' (ren xi P).
Proof.
  induction 1 as [G x Hx He | G x P Hx Ht IH
                 | G G1 G2 x A B P Q Hx Hs HP IHP HQ IHQ
                 | G x A B P Hx Ht IH | G x A B P Hx Ht IH
                 | G x A B P Hx Ht IH | G x A B P Q Hx HP IHP HQ IHQ
                 | G G1 G2 A P Q Hs HP IHP HQ IHQ];
    intros xi zeta G' Hr; simpl;
    try (destruct (proj1 Hr x ltac:(congruence)) as [Hz Hx']).
  - apply T_close; [congruence |].
    apply (rn_empty xi zeta (upd G x None)); [apply rn_upd | exact He]; auto.
  - apply T_wait; [congruence |]. apply (IH xi zeta); apply rn_upd; assumption.
  - destruct (rn_split _ _ _ _ _ _ (rn_upd _ _ _ _ x None Hr Hz) Hs)
      as (G1' & G2' & Hs' & Hr1 & Hr2).
    apply (T_send _ G1' G2' _ A B); [congruence | exact Hs' | |].
    + apply (IHP _ (up_ren zeta)). apply rn_up, Hr1.
    + apply (IHQ _ zeta). apply rn_upd; assumption.
  - apply (T_recv _ _ A B); [congruence |].
    apply (IH _ (up_ren zeta)). apply rn_up, rn_upd; assumption.
  - apply (T_selL _ _ A B); [congruence |].
    apply (IH _ zeta). apply rn_upd; assumption.
  - apply (T_selR _ _ A B); [congruence |].
    apply (IH _ zeta). apply rn_upd; assumption.
  - apply (T_offer _ _ A B);
      [congruence | apply (IHP _ zeta) | apply (IHQ _ zeta)];
      apply rn_upd; assumption.
  - destruct (rn_split _ _ _ _ _ _ Hr Hs) as (G1' & G2' & Hs' & Hr1 & Hr2).
    apply (T_cut _ G1' G2'); [exact Hs' | apply (IHP _ (up_ren zeta))
      | apply (IHQ _ (up_ren zeta))]; apply rn_up; assumption.
Qed.

(** Typing depends only on the entries of the context. *)
Corollary proc_ok_ext G G' P :
  (forall x, G x = G' x) -> proc_ok G P -> proc_ok G' P.
Proof.
  intros E H. rewrite <- (ren_id P (fun x => x)) by reflexivity.
  apply (typing_ren _ _ H (fun x => x) (fun x => x)).
  split; intros x Hx; rewrite ?E in *; auto.
Qed.

(** * Linearity *)

(** A process uses exactly the endpoints it holds. *)
Theorem occurs_iff G P : proc_ok G P ->
  forall k, occurs k P = true <-> G k <> None.
Proof.
  induction 1 as [G x Hx He | G x P Hx Ht IH
                 | G G1 G2 x A B P Q Hx Hs HP IHP HQ IHQ
                 | G x A B P Hx Ht IH | G x A B P Hx Ht IH
                 | G x A B P Hx Ht IH | G x A B P Q Hx HP IHP HQ IHQ
                 | G G1 G2 A P Q Hs HP IHP HQ IHQ];
    intros k; simpl; rewrite ?orb_true_iff;
    try (destruct (Nat.eqb_spec x k) as [<- | Hne];
         [split; [intros _; congruence | auto] |]).
  - split; [discriminate |]. intros Hk. exfalso. apply Hk.
    specialize (He k). unfold upd in He.
    destruct (Nat.eqb_spec k x); congruence.
  - rewrite IH. unfold upd. destruct (Nat.eqb_spec k x); [congruence |].
    intuition discriminate.
  - rewrite IHP, IHQ. simpl. unfold upd. specialize (Hs k). unfold upd in Hs.
    destruct (Nat.eqb_spec k x); [congruence |].
    destruct Hs as [[-> ->] | [-> ->]]; intuition congruence.
  - rewrite IH. simpl. unfold upd. destruct (Nat.eqb_spec k x); [congruence |].
    intuition discriminate.
  - rewrite IH. unfold upd. destruct (Nat.eqb_spec k x); [congruence |].
    intuition discriminate.
  - rewrite IH. unfold upd. destruct (Nat.eqb_spec k x); [congruence |].
    intuition discriminate.
  - rewrite IHP, IHQ. unfold upd. destruct (Nat.eqb_spec k x); [congruence |].
    intuition discriminate.
  - rewrite IHP, IHQ. simpl. specialize (Hs k).
    destruct Hs as [[-> ->] | [-> ->]]; intuition congruence.
Qed.

Corollary occurs_false G P k : proc_ok G P -> G k = None -> occurs k P = false.
Proof.
  intros H Hk. destruct (occurs k P) eqn:E; [| reflexivity].
  apply (occurs_iff _ _ H) in E. congruence.
Qed.
