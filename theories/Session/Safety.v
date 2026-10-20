(** Subject reduction for classical processes, and communication
    safety: when both sides of a cut act on its channel, their actions
    match and the cut reduces.

    Source: Written here, following the preservation of typing by cut
    reduction in Wadler (Propositions as Sessions, JFP 24(2-3), 2014,
    the version read; first at ICFP 2012), §3.7, Theorem 1, p. 404,
    where it is cut elimination for classical linear logic, and the
    subject reduction and session fidelity of Caires and Pfenning
    (Session Types as Intuitionistic Linear Propositions, CONCUR 2010,
    author's version, §5, Theorem 5.6, p. 12).

    System: Session. Layer: syntactic metatheory.
    Dependencies: Session.Syntax, Session.Typing, Session.Contexts,
    Session.Renaming, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith.
From Loquat.Session Require Import Syntax Typing Contexts Renaming.

(** * Generation lemmas *)

Lemma cut_inv G A P Q : proc_ok G (cut A P Q) -> exists G1 G2,
  split G G1 G2 /\ proc_ok (scons (Some A) G1) P /\
  proc_ok (scons (Some (dual A)) G2) Q.
Proof. intros H; inversion H; subst; eauto. Qed.

Lemma close_inv G x : proc_ok G (close x) ->
  G x = Some One /\ empty (upd G x None).
Proof. intros H; inversion H; subst; auto. Qed.

Lemma wait_inv G x P : proc_ok G (wait x P) ->
  G x = Some Bot /\ proc_ok (upd G x None) P.
Proof. intros H; inversion H; subst; auto. Qed.

Lemma send_inv G x P Q : proc_ok G (send x P Q) -> exists G1 G2 A B,
  G x = Some (Tensor A B) /\ split (upd G x None) G1 G2 /\
  proc_ok (scons (Some A) G1) P /\ proc_ok (upd G2 x (Some B)) Q.
Proof. intros H; inversion H; subst; eauto 10. Qed.

Lemma recv_inv G x P : proc_ok G (recv x P) -> exists A B,
  G x = Some (Par A B) /\ proc_ok (scons (Some A) (upd G x (Some B))) P.
Proof. intros H; inversion H; subst; eauto. Qed.

Lemma selL_inv G x P : proc_ok G (selL x P) -> exists A B,
  G x = Some (Plus A B) /\ proc_ok (upd G x (Some A)) P.
Proof. intros H; inversion H; subst; eauto. Qed.

Lemma selR_inv G x P : proc_ok G (selR x P) -> exists A B,
  G x = Some (Plus A B) /\ proc_ok (upd G x (Some B)) P.
Proof. intros H; inversion H; subst; eauto. Qed.

Lemma offer_inv G x P Q : proc_ok G (offer x P Q) -> exists A B,
  G x = Some (With A B) /\ proc_ok (upd G x (Some A)) P /\
  proc_ok (upd G x (Some B)) Q.
Proof. intros H; inversion H; subst; eauto 6. Qed.

(** * Preservation *)

Ltac ext H := eapply proc_ok_ext; [| exact H]; intros [|[|?]]; reflexivity.

Theorem preservation P P' : step P P' ->
  forall G, proc_ok G P -> proc_ok G P'.
Proof.
  induction 1 as [Q | A B P Q R | A B P Q R | A B P Q R | A x P Q
                 | A x P P' Q Hocc | A x P P' Q Hocc | A x P Q | A x P Q
                 | A x P Q | A x P P' Q | A P P' Q Hst IH | A P Q R Hst IH];
    intros G Ht; destruct (cut_inv _ _ _ _ Ht) as (G1 & G2 & Hs & TP & TQ).
  - destruct (close_inv _ _ TP) as [_ He].
    destruct (wait_inv _ _ _ TQ) as [_ TQ0].
    apply (typing_ren _ _ TQ0 pred S), rn_pred; [reflexivity |].
    intros n. symmetry. exact (split_empty_l _ _ _ Hs (fun m => He (S m)) n).
  - destruct (send_inv _ _ _ _ TP)
      as (H1 & H2 & A' & B' & Hx & Hs1 & TP1 & TQ1).
    destruct (recv_inv _ _ _ TQ) as (C & D & Hy & TR).
    simpl in Hx, Hy. injection Hx as <- <-. injection Hy as <- <-.
    assert (H10 : H1 0 = None) by (destruct (Hs1 0) as [[] | []]; auto).
    assert (Hs2 : split G1 (tail H2) (tail H1))
      by (apply split_comm, (split_ext _ _ _ _ _ _ (split_tail _ _ _ Hs1));
          reflexivity).
    destruct (split_assoc _ _ _ _ _ Hs Hs2) as [Hs3 Hs4].
    apply (T_cut _ _ _ _ _ _ Hs3); [ext TQ1 |].
    apply (T_cut _ (scons None (tail H1)) (scons (Some (dual B)) G2));
      [now apply split_scons_r | | ext TR].
    eapply proc_ok_ext; [| exact TP1].
    intros [|n]; [reflexivity | apply (scons_tail _ n H10)].
  - destruct (selL_inv _ _ _ TP) as (A' & B' & Hx & TP0).
    destruct (offer_inv _ _ _ _ TQ) as (C & D & Hy & TQ0 & _).
    simpl in Hx, Hy. injection Hx as <- <-. injection Hy as <- <-.
    apply (T_cut _ _ _ _ _ _ Hs); [ext TP0 | ext TQ0].
  - destruct (selR_inv _ _ _ TP) as (A' & B' & Hx & TP0).
    destruct (offer_inv _ _ _ _ TQ) as (C & D & Hy & _ & TQ0).
    simpl in Hx, Hy. injection Hx as <- <-. injection Hy as <- <-.
    apply (T_cut _ _ _ _ _ _ Hs); [ext TP0 | ext TQ0].
  - destruct (wait_inv _ _ _ TP) as [Hx TP0]. simpl in Hx.
    destruct (split_some_l _ _ _ x Hs ltac:(congruence)) as [Ex E2].
    apply T_wait; [congruence |].
    apply (T_cut _ (upd G1 x None) G2); [now apply split_upd_l | | exact TQ].
    exact (proc_ok_ext _ _ _ (upd_scons _ _ _ _) TP0).
  - destruct (send_inv _ _ _ _ TP) as (H1 & H2 & C & D & Hx & Hs1 & TP1 & TP2).
    simpl in Hx.
    destruct (split_some_l _ _ _ x Hs ltac:(congruence)) as [Ex E2].
    assert (H10 : H1 0 = None).
    { destruct (H1 0) eqn:E; [| reflexivity].
      enough (occurs 1 P = true) by congruence.
      apply (occurs_iff _ _ TP1 1). simpl. congruence. }
    assert (H20 : H2 0 = Some A)
      by (destruct (Hs1 0) as [[] | []]; unfold upd in *; simpl in *;
          congruence).
    assert (Hs2 : split (upd G1 x None) (tail H1) (tail H2))
      by (apply (split_ext _ _ _ _ _ _ (split_tail _ _ _ Hs1)); reflexivity).
    destruct (split_assoc _ _ _ _ _ (split_upd_l _ _ _ x None Hs E2) Hs2)
      as [Hs3 Hs4].
    apply (T_send _ (tail H1) (merge (tail H2) G2) _ C D);
      [congruence | exact Hs3 | |].
    + apply (typing_ren _ _ TP1 (up_ren pred) (up_ren S)), rn_up, rn_pred;
        [exact H10 | reflexivity].
    + apply (T_cut _ (upd (tail H2) x (Some D)) G2);
        [now apply split_upd_l | | exact TQ].
      eapply proc_ok_ext; [| exact TP2].
      intros [|n]; [unfold upd; simpl; exact H20 | reflexivity].
  - destruct (send_inv _ _ _ _ TP) as (H1 & H2 & C & D & Hx & Hs1 & TP1 & TP2).
    simpl in Hx.
    destruct (split_some_l _ _ _ x Hs ltac:(congruence)) as [Ex E2].
    assert (H20 : H2 0 = None).
    { destruct (H2 0) eqn:E; [| reflexivity].
      enough (occurs 0 P' = true) by congruence.
      apply (occurs_iff _ _ TP2 0). unfold upd. simpl. congruence. }
    assert (H10 : H1 0 = Some A)
      by (destruct (Hs1 0) as [[] | []]; unfold upd in *; simpl in *;
          congruence).
    assert (Hs2 : split (upd G1 x None) (tail H2) (tail H1))
      by (apply split_comm, (split_ext _ _ _ _ _ _ (split_tail _ _ _ Hs1));
          reflexivity).
    destruct (split_assoc _ _ _ _ _ (split_upd_l _ _ _ x None Hs E2) Hs2)
      as [Hs3 Hs4].
    apply (T_send _ (merge (tail H1) G2) (tail H2) _ C D);
      [congruence | exact (split_comm _ _ _ Hs3) | |].
    + apply (T_cut _ (scons (Some C) (tail H1)) (scons None G2));
        [now apply split_scons_l | |].
      * apply (typing_ren _ _ TP1 swap swap), rn_swap.
        intros [|[|n]]; simpl; auto.
      * apply (typing_ren _ _ TQ (up_ren S) (up_ren pred)), rn_up, rn_S;
          reflexivity.
    + apply (typing_ren _ _ TP2 pred S), rn_pred; [| reflexivity].
      unfold upd. simpl. exact H20.
  - destruct (recv_inv _ _ _ TP) as (C & D & Hx & TP0). simpl in Hx.
    destruct (split_some_l _ _ _ x Hs ltac:(congruence)) as [Ex E2].
    apply (T_recv _ _ C D); [congruence |].
    apply (T_cut _ (scons (Some C) (upd G1 x (Some D))) (scons None G2));
      [now apply split_scons_l, split_upd_l | |].
    + apply (typing_ren _ _ TP0 swap swap), rn_swap.
      intros [|[|n]]; reflexivity.
    + apply (typing_ren _ _ TQ (up_ren S) (up_ren pred)), rn_up, rn_S;
        reflexivity.
  - destruct (selL_inv _ _ _ TP) as (C & D & Hx & TP0). simpl in Hx.
    destruct (split_some_l _ _ _ x Hs ltac:(congruence)) as [Ex E2].
    apply (T_selL _ _ C D); [congruence |].
    apply (T_cut _ (upd G1 x (Some C)) G2);
      [now apply split_upd_l | | exact TQ].
    exact (proc_ok_ext _ _ _ (upd_scons _ _ _ _) TP0).
  - destruct (selR_inv _ _ _ TP) as (C & D & Hx & TP0). simpl in Hx.
    destruct (split_some_l _ _ _ x Hs ltac:(congruence)) as [Ex E2].
    apply (T_selR _ _ C D); [congruence |].
    apply (T_cut _ (upd G1 x (Some D)) G2);
      [now apply split_upd_l | | exact TQ].
    exact (proc_ok_ext _ _ _ (upd_scons _ _ _ _) TP0).
  - destruct (offer_inv _ _ _ _ TP) as (C & D & Hx & TP1 & TP2). simpl in Hx.
    destruct (split_some_l _ _ _ x Hs ltac:(congruence)) as [Ex E2].
    apply (T_offer _ _ C D); [congruence | |].
    + apply (T_cut _ (upd G1 x (Some C)) G2);
        [now apply split_upd_l | | exact TQ].
      exact (proc_ok_ext _ _ _ (upd_scons _ _ _ _) TP1).
    + apply (T_cut _ (upd G1 x (Some D)) G2);
        [now apply split_upd_l | | exact TQ].
      exact (proc_ok_ext _ _ _ (upd_scons _ _ _ _) TP2).
  - exact (T_cut _ _ _ _ _ _ Hs (IH _ TP) TQ).
  - apply IH, (T_cut _ G2 G1); [now apply split_comm | exact TQ |].
    now rewrite dual_involutive.
Qed.

(** * Communication safety *)

(** When both sides of a cut act on its channel, the actions are dual
    and the cut reduces: no process sends where its peer selects. *)
Theorem comm_safe G A P Q : proc_ok G (cut A P Q) ->
  subject P = Some 0 -> subject Q = Some 0 -> exists R, step (cut A P Q) R.
Proof.
  intros Ht HP HQ. destruct (cut_inv _ _ _ _ Ht) as (G1 & G2 & Hs & TP & TQ).
  destruct P; simpl in HP; try discriminate; injection HP as ->;
    destruct Q; simpl in HQ; try discriminate; injection HQ as ->;
    inversion TP; subst; inversion TQ; subst; simpl in *;
    repeat match goal with H : Some _ = Some _ |- _ => injection H as H end;
    subst; simpl in *; try discriminate;
    eexists; first [ apply S_close | apply S_send | apply S_selL | apply S_selR
                   | apply S_sym; simpl;
                     first [ apply S_close | apply S_send | apply S_selL
                           | apply S_selR ] ].
Qed.
