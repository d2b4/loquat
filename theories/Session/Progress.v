(** Deadlock freedom for classical processes: every well-typed cut
    reduces, so a process reached by reduction either reduces again or
    acts on an endpoint it holds, waiting for its environment. No
    process is typed in the empty context, so the theorem is about
    open processes.

    Source: Written here, following the deadlock freedom of Wadler
    (Propositions as Sessions, JFP 24(2-3), 2014, the version read;
    first at ICFP 2012), §3.7, pp. 404-405, where it is the top-level
    step of cut elimination (Theorem 2), and the progress of Caires and
    Pfenning (Session Types as Intuitionistic Linear Propositions,
    CONCUR 2010, author's version, §5, Theorem 5.8, p. 12). The empty
    context is ruled out by the two-valued model of classical linear
    logic, which validates every rule; this argument is written here.

    System: Session. Layer: semantic metatheory.
    Dependencies: Session.Syntax, Session.Typing, Session.Contexts,
    Session.Renaming, Session.Safety, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Bool Relations.
From Loquat.Session Require Import Syntax Typing Contexts Renaming Safety.

(** * Every well-typed cut reduces *)

(** The subject of an action is an endpoint it holds. *)
Lemma subject_held G P x : proc_ok G P -> subject P = Some x -> G x <> None.
Proof.
  intros H Hs. inversion H; subst; simpl in Hs; try discriminate;
    injection Hs as <-; congruence.
Qed.

(** An action on another channel than the cut's commutes out of it. A
    [send] on another channel passes the cut's channel to exactly one of
    its continuations, and the conversion for that one applies. *)
Lemma commute G A P Q x : proc_ok G (cut A P Q) -> subject P = Some (S x) ->
  exists R, step (cut A P Q) R.
Proof.
  intros Ht HP. destruct (cut_inv _ _ _ _ Ht) as (G1 & G2 & Hs & TP & TQ).
  destruct P as [n | n P | n P P' | n P | n P | n P | n P P' | B P P'];
    simpl in HP; try discriminate; injection HP as ->.
  - destruct (close_inv _ _ TP) as [_ He]. specialize (He 0). discriminate.
  - eexists. apply C_wait.
  - destruct (send_inv _ _ _ _ TP) as (H1 & H2 & C & D & _ & Hs1 & TP1 & TP2).
    destruct (Hs1 0) as [[_ E] | [E _]]; eexists.
    + apply C_send_l, (occurs_false _ _ _ TP2). exact E.
    + apply C_send_r, (occurs_false _ _ _ TP1). exact E.
  - eexists. apply C_recv.
  - eexists. apply C_selL.
  - eexists. apply C_selR.
  - eexists. apply C_offer.
Qed.

Theorem progress P : forall G, proc_ok G P -> subject P = None ->
  exists P', step P P'.
Proof.
  induction P as [| | | | | | | A P IHP Q IHQ]; intros G Ht Hs;
    try discriminate.
  destruct (cut_inv _ _ _ _ Ht) as (G1 & G2 & Hs' & TP & TQ).
  assert (Ht' : proc_ok G (cut (dual A) Q P)).
  { apply (T_cut _ G2 G1); [now apply split_comm | exact TQ |].
    now rewrite dual_involutive. }
  destruct (subject P) as [[|x] |] eqn:EP.
  - destruct (subject Q) as [[|y] |] eqn:EQ.
    + exact (comm_safe _ _ _ _ Ht EP EQ).
    + destruct (commute _ _ _ _ _ Ht' EQ) as [R HR].
      exists R. now apply S_sym.
    + destruct (IHQ _ TQ eq_refl) as [Q' HQ].
      eexists. apply S_sym, S_cut, HQ.
  - exact (commute _ _ _ _ _ Ht EP).
  - destruct (IHP _ TP eq_refl) as [P' HP].
    eexists. apply S_cut, HP.
Qed.

(** * Deadlock freedom *)

Corollary preservation_steps G P P' : steps P P' -> proc_ok G P ->
  proc_ok G P'.
Proof.
  induction 1 as [| P P1 P' Hst _ IH]; [auto |].
  intros Ht. apply IH, (preservation _ _ Hst _ Ht).
Qed.

(** A process reached from a well-typed one reduces, or its first
    action is on an endpoint of its context. *)
Theorem deadlock_freedom G P P' : proc_ok G P -> steps P P' ->
  (exists P'', step P' P'') \/ (exists x, subject P' = Some x /\ G x <> None).
Proof.
  intros Ht Hst. pose proof (preservation_steps _ _ _ Hst Ht) as Ht'.
  destruct (subject P') as [x |] eqn:E.
  - right. exists x. split; [reflexivity | exact (subject_held _ _ _ Ht' E)].
  - left. exact (progress _ _ Ht' E).
Qed.

(** * No process is closed *)

(** The two-valued model: units are true and false, the conjunctions
    [Tensor] and [With] are "and", the disjunctions [Par] and [Plus] are
    "or", and duality is negation. *)
Fixpoint val (A : sty) : bool :=
  match A with
  | One => true
  | Bot => false
  | Tensor A B | With A B => val A && val B
  | Par A B | Plus A B => val A || val B
  end.

Lemma val_dual A : val (dual A) = negb (val A).
Proof.
  induction A; simpl; rewrite ?IHA1, ?IHA2;
    try destruct (val A1), (val A2); reflexivity.
Qed.

Definition tv (a : option sty) : bool :=
  match a with Some A => val A | None => false end.

(** A sequent holds when one of its endpoints is true. *)
Definition holds (G : ctx) : Prop := exists x, tv (G x) = true.

Lemma holds_scons a G : holds (scons a G) -> tv a = true \/ holds G.
Proof. intros [[|n] Hn]; [left | right; exists n]; exact Hn. Qed.

Lemma holds_upd G x a : holds (upd G x a) -> tv a = true \/ holds G.
Proof.
  intros [y Hy]. unfold upd in Hy.
  destruct (Nat.eqb_spec y x); [left | right; exists y]; exact Hy.
Qed.

Lemma holds_split G G1 G2 : split G G1 G2 -> holds G1 \/ holds G2 -> holds G.
Proof.
  intros Hs [[y Hy] | [y Hy]]; exists y;
    destruct (Hs y) as [[E1 E2] | [E1 E2]];
    [rewrite <- E1 | rewrite E1 in Hy | rewrite E2 in Hy | rewrite <- E2];
    first [exact Hy | discriminate].
Qed.

Lemma holds_at G x A : G x = Some A -> val A = true -> holds G.
Proof. intros E H. exists x. rewrite E. exact H. Qed.

(** Every rule is sound in the model. *)
Lemma proc_ok_holds G P : proc_ok G P -> holds G.
Proof.
  induction 1 as [G x Hx He | G x P Hx Ht IH
                 | G G1 G2 x A B P Q Hx Hs HP IHP HQ IHQ
                 | G x A B P Hx Ht IH | G x A B P Hx Ht IH
                 | G x A B P Hx Ht IH | G x A B P Q Hx HP IHP HQ IHQ
                 | G G1 G2 A P Q Hs HP IHP HQ IHQ].
  - exact (holds_at _ _ _ Hx eq_refl).
  - destruct (holds_upd _ _ _ IH) as [E | H]; [discriminate | exact H].
  - destruct (holds_scons _ _ IHP) as [EA | H1].
    + destruct (holds_upd _ _ _ IHQ) as [EB | H2].
      * apply (holds_at _ _ _ Hx). simpl in *. now rewrite EA, EB.
      * destruct (holds_upd _ _ _ (holds_split _ _ _ Hs (or_intror H2)))
          as [E | H]; [discriminate | exact H].
    + destruct (holds_upd _ _ _ (holds_split _ _ _ Hs (or_introl H1)))
        as [E | H]; [discriminate | exact H].
  - destruct (holds_scons _ _ IH) as [EA | H].
    + apply (holds_at _ _ _ Hx). simpl in *. now rewrite EA.
    + destruct (holds_upd _ _ _ H) as [EB | H']; [| exact H'].
      apply (holds_at _ _ _ Hx). simpl in *. now rewrite EB, orb_true_r.
  - destruct (holds_upd _ _ _ IH) as [EA | H]; [| exact H].
    apply (holds_at _ _ _ Hx). simpl in *. now rewrite EA.
  - destruct (holds_upd _ _ _ IH) as [EB | H]; [| exact H].
    apply (holds_at _ _ _ Hx). simpl in *. now rewrite EB, orb_true_r.
  - destruct (holds_upd _ _ _ IHP) as [EA | H]; [| exact H].
    destruct (holds_upd _ _ _ IHQ) as [EB | H]; [| exact H].
    apply (holds_at _ _ _ Hx). simpl in *. now rewrite EA, EB.
  - apply (holds_split _ _ _ Hs).
    destruct (holds_scons _ _ IHP) as [EA | H1]; [| now left].
    destruct (holds_scons _ _ IHQ) as [ED | H2]; [| now right].
    simpl in EA, ED. rewrite val_dual, EA in ED. discriminate.
Qed.

Theorem no_closed G P : empty G -> ~ proc_ok G P.
Proof.
  intros He Ht. destruct (proc_ok_holds _ _ Ht) as [x Hx].
  rewrite (He x) in Hx. discriminate.
Qed.

Example ping_progress : exists P', step ping P'.
Proof. exact (progress _ _ ping_typed eq_refl). Qed.
