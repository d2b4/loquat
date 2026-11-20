(** Readings whose terms readback writes, for C5's consistency (part
    (w2) of docs/plans/c5-cons.md): a reading is written ([rwr]) when
    the terms it holds have ConsistencyWritten.v's shape [wr] under
    their successors ([wrs]), a neutral's payload a neutral head, and
    the readings of its environments, tubes and paths at every stage
    are written. Written terms and readings are kept by renaming
    ([wr_ren], [rwr_ren]), by Domain.v's constants and operations, and
    by lifts ([wr_pushlift], [rwr_lift]).

    Source: Written here, following C5's Domain.v, whose readings and
    operations it follows clause by clause.

    System: CartesianTarget. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianTarget Require Import Domain NfOfInvNe ConsistencyWritten.
Import ListNotations.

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

(** * Renaming *)

Lemma ne_head_ren xi t : ne_head t -> ne_head (tm_ren xi t).
Proof.
  destruct t; cbn; try exact (fun h => h).
  match goal with T : ty |- _ => destruct T end; cbn; exact (fun h => h).
Qed.

Lemma ne_head_ren_inv xi t : ne_head (tm_ren xi t) -> ne_head t.
Proof.
  destruct t; cbn; try exact (fun h => h).
  match goal with T : ty |- _ => destruct T end; cbn; exact (fun h => h).
Qed.

Lemma canon_head_ren xi T t : canon_head (ty_ren xi T) (tm_ren xi t) = canon_head T t.
Proof. destruct T, t; reflexivity. Qed.

Lemma sys_ents_ren xi Cs s :
  sys_ents Cs (tm_ren xi s) = map (fun p => (Datatypes.fst p, tm_ren xi (Datatypes.snd p))) (sys_ents Cs s).
Proof.
  revert s; induction Cs as [| C Cs IH]; intros s; [reflexivity |].
  destruct s; try reflexivity; cbn; rewrite IH; reflexivity.
Qed.

Theorem wr_ren xi t : wr t -> wr (tm_ren xi t).
Proof.
  induction 1 as [| | | | | | | | | | | | T r r' c s b Hst _ IHb _ IHs _ IHT | |t Hn Hl];
    cbn; try (constructor; assumption).
  - constructor.
    + intros [Hc He]; apply Hst; rewrite canon_head_ren in Hc; split; [exact Hc |].
      intros C n Hin Hok; rewrite <- (canon_head_ren xi T n), <- (canon_head_ren xi T b).
      apply (He C (tm_ren xi n)); [| exact Hok].
      rewrite sys_ents_ren; apply in_map_iff; exists (C, n); split; [reflexivity | exact Hin].
    + exact IHb.
    + intros C n Hin Hok; rewrite sys_ents_ren in Hin; apply in_map_iff in Hin as ([C' n'] & E & Hin).
      cbn in E; injection E as <- <-; exact (IHs C' n' Hin Hok).
    + intros e E; destruct T; try discriminate; cbn in E; injection E as <-; apply IHT; reflexivity.
  - apply wr_other; [intros h; exact (Hn (ne_head_ren_inv xi t h)) |].
    intros e E; destruct t; try discriminate; exact (Hl t eq_refl).
Qed.

Lemma wrs_ren xi t : wrs t -> wrs (tm_ren xi t).
Proof.
  induction t; cbn; try (intros h; exact (wr_ren xi _ h)); exact IHt.
Qed.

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

Theorem rwr_ren xi a : rwr a -> rwr (rd_ren xi a).
Proof.
  induction a as [t | A rho IH delta e | t rho IH delta | a1 IH1 a2 IH2 | f IH | a1 IH
                 | r r' c t IHt u IHu | A rho IH delta | a1 IH | a1 IH | c a1 IH |];
    cbn; intros h.
  - exact (wrs_ren xi t h).
  - destruct h as (h1 & h2 & h3); split; [exact (wr_ren xi e h1) |].
    split; [exact (ne_head_ren xi e h2) | intros j s; apply IH, h3].
  - intros j s; apply IH, h.
  - destruct h; split; [apply IH1 | apply IH2]; assumption.
  - intros r; apply IH, h.
  - apply IH, h.
  - destruct h as [h1 h2]; split; intros s; [apply IHt, h1 | apply IHu, h2].
  - intros j s; apply IH, h.
  - apply IH, h.
  - apply IH, h.
  - apply IH, h.
  - exact I.
Qed.

Lemma vwr_ren xi v : vwr v -> vwr (vren xi v).
Proof. intros h s; exact (rwr_ren xi _ (h s)). Qed.

Lemma ewr_renv xi rho : ewr rho -> ewr (renv xi rho).
Proof. intros h j; exact (vwr_ren xi _ (h j)). Qed.

(** * The constants and the operations of Domain.v *)

Lemma vwr_bot : vwr vbot.
Proof. intros s; exact I. Qed.

Lemma vwr_dummy : vwr vdummy.
Proof. intros s; exact wrs_abort. Qed.

Lemma vwr_var0 : vwr vvar0.
Proof. intros s; constructor. Qed.

Lemma vwr_nf t : wrs t -> vwr (fun _ => RNf t).
Proof. intros h s; exact h. Qed.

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

Lemma vwr_loop0 : vwr vloop0.
Proof. intros s; unfold vloop0, rloop; destruct (s 0); wr_other_tac. Qed.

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
