(** A type checker for classical processes, proved sound and complete,
    so typing is decidable for contexts with finitely many endpoints.
    Instead of guessing how to split a context at a [send] or a cut,
    the checker gives each endpoint to the side in which its channel
    occurs, which is the only split that can succeed.

    Source: Written here, following the checker of `STLC/Checker.v`,
    with the split read off from the free channels: a well-typed
    process uses exactly the endpoints it holds (`occurs_iff`, the
    linearity of the typing of Wadler, Propositions as Sessions, JFP
    24(2-3), 2014, Fig. 1, p. 391, whose rules split the context).

    System: Session. Layer: algorithms.
    Dependencies: Session.Syntax, Session.Typing, Session.Renaming,
    Session.Safety, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Bool List Lia.
From Loquat.Session Require Import Syntax Typing Renaming Safety.

(** * Finite contexts *)

(** [support n G]: every endpoint of [G] is below [n]. *)
Definition support (n : nat) (G : ctx) : Prop := forall x, n <= x -> G x = None.

Lemma support_scons n G a : support n G -> support (S n) (scons a G).
Proof.
  intros H [|x] Hx; [inversion Hx | apply H, le_S_n, Hx].
Qed.

Lemma held_below n G x : support n G -> G x <> None -> x < n.
Proof.
  intros H Hx. destruct (Nat.lt_ge_cases x n) as [| Hge]; [assumption |].
  exfalso. apply Hx, H, Hge.
Qed.

Lemma support_upd n G x a : support n G -> (a = None \/ x < n) ->
  support n (upd G x a).
Proof.
  intros H Ha y Hy. unfold upd. destruct (Nat.eqb_spec y x) as [-> |].
  - destruct Ha as [-> | Hx]; [reflexivity | lia].
  - apply H, Hy.
Qed.

(** The two parts of a context cut by a test on its channels. *)
Definition keep (f : nat -> bool) (G : ctx) : ctx :=
  fun k => if f k then G k else None.

Definition drop (f : nat -> bool) (G : ctx) : ctx :=
  fun k => if f k then None else G k.

Lemma support_keep n f G : support n G -> support n (keep f G).
Proof. intros H x Hx. unfold keep. destruct (f x); auto. Qed.

Lemma support_drop n f G : support n G -> support n (drop f G).
Proof. intros H x Hx. unfold drop. destruct (f x); auto. Qed.

Lemma split_keep_drop f G : split G (keep f G) (drop f G).
Proof. intros k. unfold keep, drop. destruct (f k); auto. Qed.

(** A split whose first part holds the endpoints that pass the test is
    the one cut by the test. *)
Lemma split_by f G G1 G2 : split G G1 G2 ->
  (forall k, f k = true <-> G1 k <> None) ->
  (forall k, G1 k = keep f G k) /\ (forall k, G2 k = drop f G k).
Proof.
  intros Hs Hf. split; intros k; unfold keep, drop; specialize (Hf k);
    destruct (Hs k) as [[E1 E2] | [E1 E2]], (f k), (G1 k);
    intuition congruence.
Qed.

(** [none_below n G]: no endpoint of [G] is below [n]. *)
Definition none_below (n : nat) (G : ctx) : bool :=
  forallb (fun y => match G y with None => true | Some _ => false end)
    (seq 0 n).

Lemma none_below_spec n G : support n G ->
  none_below n G = true <-> empty G.
Proof.
  intros Hn. unfold none_below. rewrite forallb_forall. split.
  - intros H y. destruct (Nat.lt_ge_cases y n) as [Hy | Hy]; [| auto].
    specialize (H y ltac:(apply in_seq; lia)). destruct (G y); congruence.
  - intros He y _. rewrite He. reflexivity.
Qed.

(** * The checker *)

Fixpoint check (n : nat) (G : ctx) (P : proc) : bool :=
  match P with
  | close x =>
      match G x with Some One => none_below n (upd G x None) | _ => false end
  | wait x P =>
      match G x with Some Bot => check n (upd G x None) P | _ => false end
  | send x P Q =>
      match G x with
      | Some (Tensor A B) =>
          let f := fun k => occurs (S k) P in
          check (S n) (scons (Some A) (keep f (upd G x None))) P &&
          check n (upd (drop f (upd G x None)) x (Some B)) Q
      | _ => false
      end
  | recv x P =>
      match G x with
      | Some (Par A B) => check (S n) (scons (Some A) (upd G x (Some B))) P
      | _ => false
      end
  | selL x P =>
      match G x with
      | Some (Plus A B) => check n (upd G x (Some A)) P
      | _ => false
      end
  | selR x P =>
      match G x with
      | Some (Plus A B) => check n (upd G x (Some B)) P
      | _ => false
      end
  | offer x P Q =>
      match G x with
      | Some (With A B) =>
          check n (upd G x (Some A)) P && check n (upd G x (Some B)) Q
      | _ => false
      end
  | cut A P Q =>
      let f := fun k => occurs (S k) P in
      check (S n) (scons (Some A) (keep f G)) P &&
      check (S n) (scons (Some (dual A)) (drop f G)) Q
  end.

(** * Soundness and completeness *)

Theorem check_sound P : forall n G, support n G -> check n G P = true ->
  proc_ok G P.
Proof.
  induction P as [x | x P IH | x P IHP Q IHQ | x P IH | x P IH | x P IH
                 | x P IHP Q IHQ | A P IHP Q IHQ]; intros n G Hn Hc;
    simpl in Hc;
    [destruct (G x) as [[| | A B | A B | A B | A B] |] eqn:Ex;
     try discriminate;
     assert (Hx : x < n) by (apply (held_below _ G); [exact Hn | congruence])
     .. |].
  - apply T_close; [exact Ex |].
    apply (none_below_spec n); [apply support_upd; auto | exact Hc].
  - apply T_wait; [exact Ex |]. apply (IH n); [apply support_upd |]; auto.
  - apply andb_true_iff in Hc as [Hc1 Hc2].
    apply (T_send _ _ _ _ A B _ _ Ex
      (split_keep_drop (fun k => occurs (S k) P) _)).
    + apply (IHP (S n)); [| exact Hc1].
      apply support_scons, support_keep, support_upd; auto.
    + apply (IHQ n); [| exact Hc2].
      apply support_upd; [apply support_drop, support_upd |]; auto.
  - apply (T_recv _ _ A B _ Ex), (IH (S n)); [| exact Hc].
    apply support_scons, support_upd; auto.
  - apply (T_selL _ _ A B _ Ex), (IH n); [| exact Hc].
    apply support_upd; auto.
  - apply (T_selR _ _ A B _ Ex), (IH n); [| exact Hc].
    apply support_upd; auto.
  - apply andb_true_iff in Hc as [Hc1 Hc2]. apply (T_offer _ _ A B _ _ Ex).
    + apply (IHP n); [apply support_upd |]; auto.
    + apply (IHQ n); [apply support_upd |]; auto.
  - apply andb_true_iff in Hc as [Hc1 Hc2].
    apply (T_cut _ _ _ _ _ _ (split_keep_drop (fun k => occurs (S k) P) _)).
    + apply (IHP (S n)); [apply support_scons, support_keep |]; auto.
    + apply (IHQ (S n)); [apply support_scons, support_drop |]; auto.
Qed.

Lemma held_lt n G x A : support n G -> G x = Some A -> x < n.
Proof. intros Hn Hx. apply (held_below _ G); [exact Hn | congruence]. Qed.

Theorem check_complete P : forall n G, support n G -> proc_ok G P ->
  check n G P = true.
Proof.
  induction P as [x | x P IH | x P IHP Q IHQ | x P IH | x P IH | x P IH
                 | x P IHP Q IHQ | A P IHP Q IHQ]; intros n G Hn Ht; simpl.
  - destruct (close_inv _ _ Ht) as [Hx He]. rewrite Hx.
    apply none_below_spec; [apply support_upd; auto | exact He].
  - destruct (wait_inv _ _ _ Ht) as [Hx TP]. rewrite Hx.
    apply IH; [apply support_upd; auto | exact TP].
  - destruct (send_inv _ _ _ _ Ht) as (H1 & H2 & A & B & Hx & Hs & TP & TQ).
    rewrite Hx. pose proof (held_lt _ _ _ _ Hn Hx) as Hlt.
    destruct (split_by (fun k => occurs (S k) P) _ _ _ Hs) as [E1 E2].
    { intros k. exact (occurs_iff _ _ TP (S k)). }
    apply andb_true_intro; split.
    + apply IHP; [apply support_scons, support_keep, support_upd; auto |].
      eapply proc_ok_ext; [| exact TP]. intros [|k]; [reflexivity | apply E1].
    + apply IHQ;
        [apply support_upd; [apply support_drop, support_upd |]; auto |].
      eapply proc_ok_ext; [| exact TQ]. intros y. unfold upd.
      destruct (y =? x); [reflexivity | apply E2].
  - destruct (recv_inv _ _ _ Ht) as (A & B & Hx & TP). rewrite Hx.
    apply IH; [| exact TP].
    apply support_scons, support_upd; [exact Hn | right; eapply held_lt; eauto].
  - destruct (selL_inv _ _ _ Ht) as (A & B & Hx & TP). rewrite Hx.
    apply IH; [| exact TP].
    apply support_upd; [exact Hn | right; eapply held_lt; eauto].
  - destruct (selR_inv _ _ _ Ht) as (A & B & Hx & TP). rewrite Hx.
    apply IH; [| exact TP].
    apply support_upd; [exact Hn | right; eapply held_lt; eauto].
  - destruct (offer_inv _ _ _ _ Ht) as (A & B & Hx & TP & TQ). rewrite Hx.
    pose proof (held_lt _ _ _ _ Hn Hx) as Hlt.
    apply andb_true_intro; split; [apply IHP | apply IHQ];
      auto using support_upd.
  - destruct (cut_inv _ _ _ _ Ht) as (G1 & G2 & Hs & TP & TQ).
    destruct (split_by (fun k => occurs (S k) P) _ _ _ Hs) as [E1 E2].
    { intros k. exact (occurs_iff _ _ TP (S k)). }
    apply andb_true_intro; split; [apply IHP | apply IHQ];
      auto using support_scons, support_keep, support_drop;
      [eapply proc_ok_ext; [| exact TP] | eapply proc_ok_ext; [| exact TQ]];
      intros [|k]; [reflexivity | apply E1 | reflexivity | apply E2].
Qed.

Theorem check_correct n G P : support n G ->
  check n G P = true <-> proc_ok G P.
Proof.
  intros Hn. split; [apply (check_sound _ _ _ Hn) | apply check_complete, Hn].
Qed.

Theorem has_type_dec n G P : support n G -> {proc_ok G P} + {~ proc_ok G P}.
Proof.
  intros Hn. destruct (check n G P) eqn:E.
  - left. apply (check_sound _ _ _ Hn E).
  - right. intros Ht. rewrite (check_complete _ _ _ Hn Ht) in E. discriminate.
Defined. (* computes: a decider, run by reduction *)

(** * Examples *)

Lemma support_one : support 1 (scons (Some One) cnil).
Proof. intros [|x] Hx; [inversion Hx | reflexivity]. Qed.

Example check_ping : check 1 (scons (Some One) cnil) ping = true.
Proof. reflexivity. Qed.

Example check_pass : check 1 (scons (Some One) cnil) pass = true.
Proof. reflexivity. Qed.

(** The checker gives typing derivations. *)
Example pass_checked : proc_ok (scons (Some One) cnil) pass.
Proof. apply (check_correct 1), check_pass. apply support_one. Qed.

Example check_unused : check 1 (scons (Some One) cnil) (close 1) = false.
Proof. reflexivity. Qed.

(** Sending where the peer selects is rejected. *)
Example check_mismatch :
  check 1 (scons (Some One) cnil)
    (cut (Tensor One One) (send 0 (close 0) (close 0)) (selL 0 (close 1)))
  = false.
Proof. reflexivity. Qed.
