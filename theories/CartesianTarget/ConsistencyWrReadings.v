(** Readings whose terms readback writes, for C5's consistency (part
    (w2) of docs/plans/c5-cons.md): a reading is written ([rwr]) when
    the terms it holds have ConsistencyWritten.v's shape [wr] under
    their successors ([wrs]), a neutral's payload a neutral head, and
    the readings of its environments, tubes and paths at every stage
    are written. Written readings are kept by Domain.v's constants and
    operations, and by lifts ([wr_pushlift], [rwr_lift]).

    Source: Written here, following C5's Domain.v, whose readings and
    operations it follows clause by clause.

    System: CartesianTarget. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import Domain NfOfInvNe ConsistencyWritten.

(** * Written terms under successors *)

(** A term readback writes, under its successors. *)
Fixpoint wrs (t : tm) : Prop :=
  match t with
  | tsucc u => wrs u
  | t => wr t
  end.

Lemma wr_succ u : wr (tsucc u).
Proof. apply wr_other; [intros [] | intros e [=]]. Qed.

Lemma wr_abort : wr abort.
Proof. apply wr_other; [intros [] | intros e [=]]. Qed.

Lemma wrs_wr t : wrs t -> wr t.
Proof. destruct t; cbn; try exact (fun h => h); intros _; apply wr_succ. Qed.

Lemma wrs_of_wr t : (forall u, t <> tsucc u) -> wr t -> wrs t.
Proof. destruct t; cbn; try exact (fun _ h => h); intros h; exfalso; exact (h t eq_refl). Qed.

Lemma wrs_abort : wrs abort.
Proof. exact wr_abort. Qed.

(** * Readings readback writes *)

(** [rwr a]: every term the reading [a] holds is written, under its
    successors; a neutral's payload a neutral head; the readings of
    environments, tubes and paths at every stage, likewise. *)
Fixpoint rwr (a : rd) : Prop :=
  match a with
  | RNf t => wrs t
  | RNe A rho delta e => wr e /\ ne_head e /\ forall j s, rwr (rho j s)
  | RLam t rho delta => forall j s, rwr (rho j s)
  | RPair a1 a2 => rwr a1 /\ rwr a2
  | RPath f => forall r, rwr (f r)
  | RGlue a1 => rwr a1
  | RHcom r r' c t u => (forall s, rwr (t s)) /\ forall s, rwr (u s)
  | RCode A rho delta => forall j s, rwr (rho j s)
  | RInl a1 => rwr a1
  | RInr a1 => rwr a1
  | RIdPair c a1 => rwr a1
  | RBot => True
  end.

Definition vwr (v : val) : Prop := forall s, rwr (v s).
Definition ewr (rho : nat -> val) : Prop := forall j, vwr (rho j).

Lemma vwr_shift v s : vwr v -> vwr (vshift s v).
Proof. intros h s'; apply h. Qed.

Lemma ewr_venv rho s : ewr rho -> ewr (venv s rho).
Proof. intros h j s'; apply h. Qed.

Lemma ewr_econs v rho : vwr v -> ewr rho -> ewr (econs v rho).
Proof. intros hv hr [| j]; [exact hv | exact (hr j)]. Qed.

(** * The constants and the operations of Domain.v *)

Lemma vwr_dummy : vwr vdummy.
Proof. intros s; exact wrs_abort. Qed.

Lemma wr_closed_other t : ~ ne_head t -> (forall e, t <> clift e) -> (forall u, t <> tsucc u) -> wrs t.
Proof. intros h1 h2 h3; apply wrs_of_wr; [exact h3 | apply wr_other; assumption]. Qed.

Ltac wr_other_tac := apply wr_closed_other; [intros [] | intros ? [=] | intros ? [=]].

Lemma vwr_true : vwr vtrue.
Proof. intros s; wr_other_tac. Qed.

Lemma vwr_false : vwr vfalse.
Proof. intros s; wr_other_tac. Qed.

Lemma vwr_zero : vwr vzero.
Proof. intros s; wr_other_tac. Qed.

Lemma vwr_star : vwr vstar.
Proof. intros s; wr_other_tac. Qed.

Lemma vwr_base : vwr vbase.
Proof. intros s; wr_other_tac. Qed.

Lemma rwr_loop r : rwr (rloop r).
Proof. destruct r; wr_other_tac. Qed.

Lemma vwr_tube t : vwr t -> vwr (vtube t).
Proof. intros h s r; apply h. Qed.

Lemma vwr_code A rho delta : ewr rho -> vwr (vcode A rho delta).
Proof. intros h s j s'; apply h. Qed.

Lemma rwr_succ a : rwr a -> rwr (rsucc a).
Proof. destruct a; cbn; try exact (fun h => h); intros _; exact wrs_abort. Qed.

Lemma vwr_pred x : vwr x -> vwr (vpred x).
Proof.
  intros h s; unfold vpred; specialize (h s); destruct (x s) as [t | | | | | | | | | | |]; cbn in *;
    try exact wrs_abort; try exact I.
  destruct t; try exact wrs_abort; exact h.
Qed.

Lemma vwr_out x : vwr x -> vwr (vout x).
Proof.
  intros h s; unfold vout; specialize (h s); destruct (x s); cbn in *; try exact wrs_abort; easy.
Qed.

Lemma vwr_idpath x : vwr x -> vwr (vidpath x).
Proof.
  intros h s; unfold vidpath; specialize (h s); destruct (x s); cbn in *; try exact wrs_abort; easy.
Qed.

(** * Lifts *)

Lemma wr_nflift t : wr t -> wr (nflift t).
Proof.
  intros h; destruct t; cbn; first [apply wr_clift; exact h | apply wr_other; [intros [] | intros ? [=]]].
Qed.

Lemma wr_pushlift e : wr e -> wr (pushlift e).
Proof.
  induction e; intros h; try exact h; cbn.
  apply wr_nflift, IHe; inversion h; subst; [assumption | exfalso; eapply H0; reflexivity].
Qed.

Lemma rwr_lift a : rwr a -> rwr (rlift a).
Proof.
  destruct a; cbn; try exact (fun h => h); intros h.
  apply wr_clift, wrs_wr, h.
Qed.
