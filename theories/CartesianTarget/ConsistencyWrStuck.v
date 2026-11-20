(** Stuck compositions that readback writes, for C5's consistency
    (part (w2) of docs/plans/c5-cons.md): DomainCom.v's compositions at
    [bool], the natural numbers and the empty type, from a written tube
    and base, give written readings ([rwr_stuck], [rwr_stuck_nat],
    [rwr_stuck_empty]). Each composition they write stuck failed their
    test (ConsistencyWritten.v's [stuck_ok]): its base is not
    canonical, or [sys_forall] failed at an entry of the system [rsys]
    writes ([rsys_forall_false]), whose head is then another.

    Source: Written here, following C5's DomainCom.v, whose
    compositions it follows.

    System: CartesianTarget. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianTarget Require Import DomainCom ConsistencyWritten ConsistencyWrReadings.
Import ListNotations.

(** * Systems *)

(** The entry [rsys] writes at a consistent clause is its branch. *)
Lemma rsys_ents Cs f T : rsys Cs f = Some T ->
  forall C n, In (C, n) (sys_ents Cs T) -> clause_ok C = true -> f C = Some n.
Proof.
  revert T; induction Cs as [| C Cs IH]; intros T e C' n Hin Hok; cbn in e.
  - injection e as <-; destruct Hin.
  - destruct (if clause_ok C then f C else Some abort) as [m |] eqn:Ef; [| discriminate].
    destruct (rsys Cs f) as [T' |] eqn:Es; [| discriminate]; injection e as <-.
    cbn in Hin; destruct Hin as [E | Hin]; [injection E as <- <- | exact (IH T' eq_refl C' n Hin Hok)].
    rewrite Hok in Ef; exact Ef.
Qed.

(** Where [sys_forall] fails at a system [rsys] writes, some entry at a
    consistent clause fails the test. *)
Lemma rsys_forall_false Cs f p T : rsys Cs f = Some T -> sys_forall Cs f p = false ->
  exists C n, In (C, n) (sys_ents Cs T) /\ clause_ok C = true /\ p n = false.
Proof.
  revert T; induction Cs as [| C Cs IH]; intros T e Hf; cbn in e, Hf; [discriminate |].
  destruct (if clause_ok C then f C else Some abort) as [m |] eqn:Ef; [| discriminate].
  destruct (rsys Cs f) as [T' |] eqn:Es; [| discriminate]; injection e as <-.
  apply andb_false_iff in Hf as [Hf | Hf].
  - destruct (clause_ok C) eqn:Ok; [| discriminate].
    rewrite Ef in Hf; exists C, m; split; [left; reflexivity | split; assumption].
  - destruct (IH T' eq_refl Hf) as (C' & n & Hin & Hok & Hp).
    exists C', n; split; [right; exact Hin | split; assumption].
Qed.

(** A written stuck composition at [bool], the natural numbers or the
    empty type, from written branches and base, that failed its test. *)
Lemma wr_rcom_stuck A r r' a f b T :
  (forall e, A <> TEl e) ->
  (forall C t, clause_ok C = true -> f C = Some t -> wr t) -> wr b ->
  (forall Ts, rsys (nf (cshift (ccanon a))) f = Some Ts ->
     stuck_ok A (nf (cshift (ccanon a))) Ts b) ->
  rcom_stuck A r r' a f b = Some T -> wrs T.
Proof.
  intros HA Hf Hb Hst e; unfold rcom_stuck in e.
  destruct (rsys _ f) as [Ts |] eqn:Es; [| discriminate]; injection e as <-; cbn.
  apply wr_com; [exact (Hst Ts eq_refl) | exact Hb | |].
  - intros C n Hin Hok; exact (Hf C n Hok (rsys_ents _ _ _ Es C n Hin Hok)).
  - intros e E; exfalso; exact (HA e E).
Qed.

Lemma rwr_opt o : (forall t, o = Some t -> wrs t) -> rwr (opt_rd o).
Proof. destruct o as [t |]; cbn; intros h; [exact (h t eq_refl) | exact I]. Qed.

Lemma rnfo_wrs a t : rwr a -> rnfo a = Some t -> wrs t.
Proof. destruct a; cbn; intros h e; try discriminate; injection e as <-; try exact wrs_abort; exact h. Qed.

(** The branches of a tube that is written. *)
Lemma tube_wrs t : vwr t -> forall C u, rnfo (t (face_mgu C)) = Some u -> wrs u.
Proof. intros h C u e; exact (rnfo_wrs _ _ (h _) e). Qed.

(** * Composition at bool *)

Lemma bool_eqb_head bn n : canon_head TBool bn <> None -> bool_eqb bn n = false ->
  canon_head TBool n <> canon_head TBool bn.
Proof. destruct bn; cbn; try (intros h; exfalso; exact (h eq_refl)); destruct n; easy. Qed.

Theorem rwr_stuck r r' a t b : vwr t -> rwr b -> rwr (rstuck r r' a t b).
Proof.
  intros ht hb; unfold rstuck.
  destruct (rnfo b) as [bn |] eqn:Eb; [| exact I]; pose proof (rnfo_wrs b bn hb Eb) as hbn.
  destruct (bool_eqb bn bn && _) eqn:Et; [exact hbn |]; apply rwr_opt; intros T e.
  refine (wr_rcom_stuck TBool _ _ _ _ _ _ (fun e E => ltac:(discriminate)) _ (wrs_wr _ hbn) _ e).
  - intros C u _ E; exact (wrs_wr _ (tube_wrs t ht C u E)).
  - intros ? Es [Hc He]; apply andb_false_iff in Et as [Et | Et].
    + destruct bn; cbn in Hc, Et; congruence.
    + destruct (rsys_forall_false _ _ _ _ Es Et) as (C & n & Hin & Hok & Hp).
      exact (bool_eqb_head bn n Hc Hp (He C n Hin Hok)).
Qed.

(** * Composition at the natural numbers *)

Lemma wrs_npred t : wrs t -> wrs (npred t).
Proof. destruct t; cbn; intros h; try exact wrs_abort; exact h. Qed.

Lemma rcom_nat_wrs r r' a b : forall f T,
  (forall C t, f C = Some t -> wrs t) -> wrs b -> rcom_nat r r' a f b = Some T -> wrs T.
Proof.
  induction b; intros f T hf hb e; cbn in e;
    try match type of e with rcom_stuck _ _ _ _ _ _ = _ =>
      refine (wr_rcom_stuck TNat _ _ _ _ _ _ (fun e E => ltac:(discriminate)) _ (wrs_wr _ hb) _ e);
        [intros C u _ E; exact (wrs_wr _ (hf C u E)) | intros _ _ [Hc _]; exact (Hc eq_refl)] end.
  - destruct (sys_forall _ f is_zero) eqn:Et; [injection e as <-; exact hb |].
    refine (wr_rcom_stuck TNat _ _ _ _ _ _ (fun e E => ltac:(discriminate)) _ (wrs_wr _ hb) _ e);
      [intros C u _ E; exact (wrs_wr _ (hf C u E)) |].
    intros ? Es [_ He]; destruct (rsys_forall_false _ _ _ _ Es Et) as (C & n & Hin & Hok & Hp).
    specialize (He C n Hin Hok); destruct n; cbn in Hp, He; congruence.
  - destruct (sys_forall _ f is_succb) eqn:Et.
    + destruct (rcom_nat r r' a _ b) as [u |] eqn:Eu; [| discriminate]; injection e as <-; cbn.
      refine (IHb _ u _ hb Eu); intros C t' E.
      destruct (f C) as [t'' |] eqn:Ef; [| discriminate]; injection E as <-.
      exact (wrs_npred _ (hf C t'' Ef)).
    + refine (wr_rcom_stuck TNat _ _ _ _ _ _ (fun e E => ltac:(discriminate)) _ (wrs_wr _ hb) _ e);
        [intros C u _ E; exact (wrs_wr _ (hf C u E)) |].
      intros ? Es [_ He]; destruct (rsys_forall_false _ _ _ _ Es Et) as (C & n & Hin & Hok & Hp).
      specialize (He C n Hin Hok); destruct n; cbn in Hp, He; congruence.
Qed.

Theorem rwr_stuck_nat r r' a t b : vwr t -> rwr b -> rwr (rstuck_nat r r' a t b).
Proof.
  intros ht hb; unfold rstuck_nat.
  destruct (rnfo b) as [bn |] eqn:Eb; [| exact I]; apply rwr_opt; intros T e.
  exact (rcom_nat_wrs r r' a bn _ T (tube_wrs t ht) (rnfo_wrs b bn hb Eb) e).
Qed.

(** * Composition at the empty type *)

Theorem rwr_stuck_empty r r' a t b : vwr t -> rwr b -> rwr (rstuck_empty r r' a t b).
Proof.
  intros ht hb; unfold rstuck_empty.
  destruct (rnfo b) as [bn |] eqn:Eb; [| exact I]; apply rwr_opt; intros T e.
  refine (wr_rcom_stuck TEmpty _ _ _ _ _ _ (fun e E => ltac:(discriminate)) _
            (wrs_wr _ (rnfo_wrs b bn hb Eb)) _ e).
  - intros C u _ E; exact (wrs_wr _ (tube_wrs t ht C u E)).
  - intros _ _ [Hc _]; exact (Hc eq_refl).
Qed.
