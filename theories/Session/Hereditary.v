(** The hereditary normalization of classical processes: a process
    reduces to an action whose continuations satisfy the predicate in
    turn, at a lower height. The predicate is closed under reduction
    backwards and under renaming, which keeps the height, and a cut
    satisfies it exactly when its mirror image does.

    Source: Written here, for the top-level cut elimination of Wadler
    (Propositions as Sessions, JFP 24(2-3), 2014, §3.7, Theorem 2,
    p. 404) proved in Session.Normalization.

    System: Session. Layer: semantic metatheory.
    Dependencies: LibSteps.Steps, Session.Syntax, Session.Typing,
    Session.Safety, Session.Progress, Session.RenamingSteps, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia Relations.
From Loquat.LibSteps Require Import Steps.
From Loquat.Session Require Import Syntax Typing Safety Progress RenamingSteps.

(** * Reduction sequences *)

Lemma steps_cut_l A P P' Q : steps P P' -> steps (cut A P Q) (cut A P' Q).
Proof. apply (steps_cong (fun P => cut A P Q)). intros; now apply S_cut. Qed.

(** Only a cut reduces. *)
Lemma step_cut P P' : step P P' -> subject P = None.
Proof. inversion 1; reflexivity. Qed.

(** * Hereditary normalization *)

(** [hn n P]: [P] reduces to an action whose continuations satisfy
    [hn] at height below [n]. *)
Inductive hn : nat -> proc -> Prop :=
| hn_close n P x : steps P (close x) -> hn n P
| hn_wait n P x R : steps P (wait x R) -> hn n R -> hn (S n) P
| hn_send n P x R R' :
    steps P (send x R R') -> hn n R -> hn n R' -> hn (S n) P
| hn_recv n P x R : steps P (recv x R) -> hn n R -> hn (S n) P
| hn_selL n P x R : steps P (selL x R) -> hn n R -> hn (S n) P
| hn_selR n P x R : steps P (selR x R) -> hn n R -> hn (S n) P
| hn_offer n P x R R' :
    steps P (offer x R R') -> hn n R -> hn n R' -> hn (S n) P.

Definition HN (P : proc) : Prop := exists n, hn n P.

(** [top n P]: [P] is an action whose continuations satisfy [hn]
    below [n]. *)
Definition top (n : nat) (P : proc) : Prop :=
  match P with
  | close _ => True
  | wait _ R | recv _ R | selL _ R | selR _ R => exists m, n = S m /\ hn m R
  | send _ R R' | offer _ R R' => exists m, n = S m /\ hn m R /\ hn m R'
  | cut _ _ _ => False
  end.

Lemma hn_top n P : hn n P <-> exists P', steps P P' /\ top n P'.
Proof.
  split.
  - intros H; destruct H; eexists; split; try eassumption; simpl; eauto.
  - intros (P' & Hs & Ht); destruct P'; simpl in Ht;
      first [ contradiction
            | destruct Ht as (m & -> & H1 & H2); eauto using hn
            | destruct Ht as (m & -> & H1); eauto using hn
            | eauto using hn ].
Qed.

Lemma hn_back n P P' : steps P P' -> hn n P' -> hn n P.
Proof.
  intros Hs H. apply hn_top in H as (P'' & Hs' & Ht).
  apply hn_top. exists P''.
  split; [exact (steps_trans _ _ _ Hs Hs') | exact Ht].
Qed.

Lemma hn_mono n P : hn n P -> forall m, n <= m -> hn m P.
Proof.
  induction 1; intros m Hm; [eauto using hn | ..];
    (destruct m as [| m]; [lia |]); eauto using hn with arith.
Qed.

Theorem hn_ren n P : hn n P -> forall G, proc_ok G P ->
  forall xi, hn n (ren xi P).
Proof.
  induction 1 as [n P x Hs | n P x R Hs _ IH | n P x R R' Hs _ IH _ IH'
                 | n P x R Hs _ IH | n P x R Hs _ IH | n P x R Hs _ IH
                 | n P x R R' Hs _ IH _ IH'];
    intros G Ht xi; pose proof (steps_ren _ _ _ Hs Ht xi) as Hs';
    pose proof (preservation_steps _ _ _ Hs Ht) as Ht'; simpl in Hs'.
  - exact (hn_close _ _ _ Hs').
  - destruct (wait_inv _ _ _ Ht') as [_ TR].
    exact (hn_wait _ _ _ _ Hs' (IH _ TR xi)).
  - destruct (send_inv _ _ _ _ Ht') as (G1 & G2 & C & D & _ & _ & TR & TR').
    exact (hn_send _ _ _ _ _ Hs' (IH _ TR _) (IH' _ TR' xi)).
  - destruct (recv_inv _ _ _ Ht') as (C & D & _ & TR).
    exact (hn_recv _ _ _ _ Hs' (IH _ TR _)).
  - destruct (selL_inv _ _ _ Ht') as (C & D & _ & TR).
    exact (hn_selL _ _ _ _ Hs' (IH _ TR xi)).
  - destruct (selR_inv _ _ _ Ht') as (C & D & _ & TR).
    exact (hn_selR _ _ _ _ Hs' (IH _ TR xi)).
  - destruct (offer_inv _ _ _ _ Ht') as (C & D & _ & TR & TR').
    exact (hn_offer _ _ _ _ _ Hs' (IH _ TR xi) (IH' _ TR' xi)).
Qed.

(** A cut and its mirror image have the same reducts. *)
Lemma hn_sym n A P Q : hn n (cut A P Q) -> hn n (cut (dual A) Q P).
Proof.
  rewrite !hn_top. intros (P' & Hs & Ht).
  inversion Hs as [E | X Y Hst Hs']; subst; [contradiction |].
  exists P'. split; [| exact Ht].
  econstructor; [| exact Hs']. apply S_sym. rewrite dual_involutive. exact Hst.
Qed.
