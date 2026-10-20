(** Renaming channels commutes with the reduction of well-typed
    processes. Renamings compose, a process's renaming depends only on
    the channels free in it, and an injective renaming keeps an
    occurrence; with these, each reduction rule, renamed, is again an
    instance of itself. Typing supplies the one side condition that
    the rules leave implicit: a [close] cut's continuation does not use
    the closed channel.

    Source: Written here, for the cut reductions of Wadler (Propositions
    as Sessions, JFP 24(2-3), 2014, Figs. 2 to 5, pp. 392-404) as
    Session.Typing states them.

    System: Session. Layer: syntactic metatheory.
    Dependencies: Session.Syntax, Session.Typing, Session.Contexts,
    Session.Renaming, Session.Safety, Session.Progress, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Bool Relations.
From Loquat.Session Require Import Syntax Typing Contexts Renaming Safety
  Progress.

(** * Renamings compose *)

Lemma up_ren_comp xi zeta x :
  up_ren xi (up_ren zeta x) = up_ren (fun y => xi (zeta y)) x.
Proof. destruct x; reflexivity. Qed.

Lemma ren_comp P : forall xi zeta,
  ren xi (ren zeta P) = ren (fun x => xi (zeta x)) P.
Proof.
  induction P; intros xi zeta; simpl; f_equal; rewrite ?IHP, ?IHP1, ?IHP2;
    try reflexivity; apply ren_ext; intros; apply up_ren_comp.
Qed.

(** * Renaming depends only on the free channels *)

Lemma ren_ext_occ P : forall xi zeta,
  (forall x, occurs x P = true -> xi x = zeta x) -> ren xi P = ren zeta P.
Proof.
  induction P; intros xi zeta H; simpl in *; f_equal;
    try (apply H; rewrite ?orb_true_iff, ?Nat.eqb_refl; auto; fail);
    match goal with
    | IH : forall xi zeta, _ -> ren xi ?P = ren zeta ?P
      |- ren _ ?P = ren _ ?P =>
        apply IH
    end;
    first [ intros x Hx; apply H; rewrite ?orb_true_iff; auto; fail
          | intros [|k] Hk; simpl;
            [reflexivity | f_equal; apply H; rewrite ?orb_true_iff; auto] ].
Qed.

(** A renaming that sends no other channel where it sends [k] keeps
    whether [k] occurs. *)
Lemma occurs_ren_inj P : forall xi k, (forall j, xi j = xi k -> j = k) ->
  occurs (xi k) (ren xi P) = occurs k P.
Proof.
  assert (Heq : forall xi k x, (forall j, xi j = xi k -> j = k) ->
    (xi x =? xi k) = (x =? k)).
  { intros xi k x H. destruct (Nat.eqb_spec x k) as [-> | Hne];
      [apply Nat.eqb_refl |].
    apply Nat.eqb_neq. intros E. apply Hne, H, E. }
  assert (Hup : forall xi k, (forall j, xi j = xi k -> j = k) ->
    forall j, up_ren xi j = up_ren xi (S k) -> j = S k).
  { intros xi k H [|j] E; simpl in E; [discriminate |].
    f_equal. apply H. congruence. }
  induction P; intros xi k H; simpl; rewrite ?Heq by exact H;
    repeat match goal with
    | |- context [occurs (S (xi k)) (ren (up_ren xi) _)] =>
        change (S (xi k)) with (up_ren xi (S k))
    end;
    rewrite ?IHP, ?IHP1, ?IHP2 by (exact H || exact (Hup _ _ H)); reflexivity.
Qed.

(** * Renaming commutes with reduction *)

Lemma cut_flip G A P Q : proc_ok G (cut A P Q) -> proc_ok G (cut (dual A) Q P).
Proof.
  intros Ht. destruct (cut_inv _ _ _ _ Ht) as (G1 & G2 & Hs & TP & TQ).
  apply (T_cut _ G2 G1); [now apply split_comm | exact TQ |].
  now rewrite dual_involutive.
Qed.

Lemma step_eq P R R' : step P R -> R = R' -> step P R'.
Proof. intros H ->; exact H. Qed.

Theorem step_ren P P' : step P P' -> forall G, proc_ok G P ->
  forall xi, step (ren xi P) (ren xi P').
Proof.
  induction 1 as [Q | A B P Q R | A B P Q R | A B P Q R | A x P Q
                 | A x P P' Q Ho | A x P P' Q Ho | A x P Q | A x P Q | A x P Q
                 | A x P P' Q | A P P' Q Hst IH | A P Q R Hst IH];
    intros G Ht xi; simpl.
  - destruct (cut_inv _ _ _ _ Ht) as (G1 & G2 & Hs & _ & TQ).
    destruct (wait_inv _ _ _ TQ) as [_ TQ0].
    assert (Ho : occurs 0 Q = false)
      by (apply (occurs_false _ _ _ TQ0); reflexivity).
    eapply step_eq; [apply S_close |]. rewrite !ren_comp.
    apply ren_ext_occ. intros [|n] Hn; [congruence | reflexivity].
  - apply S_send.
  - apply S_selL.
  - apply S_selR.
  - apply C_wait.
  - assert (Ho' : occurs 1 (ren (up_ren (up_ren xi)) P) = false).
    { rewrite <- Ho. apply (occurs_ren_inj P (up_ren (up_ren xi)) 1).
      intros [|[|j]] E; simpl in E; congruence. }
    eapply step_eq; [apply C_send_r, Ho' |]. f_equal. rewrite !ren_comp.
    apply ren_ext_occ.
    intros [|[|n]] Hn; [reflexivity | congruence | reflexivity].
  - assert (Ho' : occurs 0 (ren (up_ren xi) P') = false).
    { rewrite <- Ho. apply (occurs_ren_inj P' (up_ren xi) 0).
      intros [|j] E; simpl in E; congruence. }
    eapply step_eq; [apply C_send_l, Ho' |].
    f_equal; [f_equal |]; rewrite !ren_comp.
    + apply ren_ext. intros [|[|n]]; reflexivity.
    + apply ren_ext. intros [|n]; reflexivity.
    + apply ren_ext_occ. intros [|n] Hn; [congruence | reflexivity].
  - eapply step_eq; [apply C_recv |]. f_equal; f_equal; rewrite !ren_comp.
    + apply ren_ext. intros [|[|n]]; reflexivity.
    + apply ren_ext. intros [|n]; reflexivity.
  - apply C_selL.
  - apply C_selR.
  - apply C_offer.
  - destruct (cut_inv _ _ _ _ Ht) as (G1 & G2 & Hs & TP & _).
    apply S_cut. exact (IH _ TP _).
  - apply S_sym. exact (IH _ (cut_flip _ _ _ _ Ht) xi).
Qed.

Corollary steps_ren G P P' : steps P P' -> proc_ok G P ->
  forall xi, steps (ren xi P) (ren xi P').
Proof.
  intros Hs. revert G. induction Hs as [| P P1 P' Hst _ IH]; intros G Ht xi.
  - constructor.
  - econstructor; [exact (step_ren _ _ Hst _ Ht xi) |].
    exact (IH _ (preservation _ _ Hst _ Ht) xi).
Qed.
