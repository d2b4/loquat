(** The evaluator's invariant on written terms at the compositions of
    sums, identity types and decodings, for C5's consistency (part (w2)
    of docs/plans/c5-cons.md): the steps of [vcom_el], [vcom_sum] and
    [vcom_id] from [ws_at n] (ConsistencyWrStmt.v). A neutral
    composition they write failed readback's test
    (ConsistencyWritten.v's [stuck_ok]): its base is not canonical
    ([stuck_of_base]), or its tube has, at a consistent clause, a
    reading that is not the base's injection or pair
    ([stuck_of_clauses]), whose readback then has another head
    ([rb_sum_inl], [rb_sum_inr], [rb_id_pair]).

    Source: Written here, following C5's Evaluation.v, whose
    compositions at sums, identity types and decodings it follows.

    System: CartesianTarget. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List Bool.
From Loquat.CartesianTarget Require Import Evaluation NfOfInvNe ConsistencyWritten ConsistencyWrReadings ConsistencyWrStuck ConsistencyWrStmt.

(** * Readback's test at the clauses *)

(** Every consistent clause has an entry in the system [rsys] writes,
    its branch. *)
Lemma rsys_ents_in Cs f T : rsys Cs f = Some T ->
  forall C, In C Cs -> clause_ok C = true -> exists n, In (C, n) (sys_ents Cs T) /\ f C = Some n.
Proof.
  revert T; induction Cs as [| C Cs IH]; intros T e C' Hin Hok; cbn in e; [destruct Hin |].
  destruct (if clause_ok C then f C else Some abort) as [m |] eqn:Ef; [| discriminate].
  destruct (rsys Cs f) as [T' |] eqn:Es; [| discriminate]; injection e as <-.
  destruct Hin as [<- | Hin].
  - rewrite Hok in Ef; exists m; split; [left; reflexivity | exact Ef].
  - destruct (IH T' eq_refl C' Hin Hok) as (n & Hn & Ef'); exists n; split; [right; exact Hn | exact Ef'].
Qed.

(** Where [clauses_forall] fails, it fails at a consistent clause. *)
Lemma clauses_forall_false Cs T p : clauses_forall Cs T p = false ->
  exists C, In C Cs /\ clause_ok C = true /\ p (T (dcomp dvar (face_mgu C))) = false.
Proof.
  unfold clauses_forall; induction Cs as [| C Cs IH]; cbn; [discriminate |].
  intros H; apply andb_false_iff in H as [H | H].
  - destruct (clause_ok C) eqn:Ok; [| discriminate]; exists C; split; [left; reflexivity | split; assumption].
  - destruct (IH H) as (C' & Hin & Hok & Hp); exists C'; split; [right; exact Hin | split; assumption].
Qed.

(** A test that failed at a clause of the tube refutes readback's test. *)
Lemma stuck_of_clauses Ty Cs f T Ts b p k :
  (forall C u, clause_ok C = true -> f C = Some u -> canon_head Ty u = Some k ->
     p (T (dcomp dvar (face_mgu C))) = true) ->
  rsys Cs f = Some Ts -> clauses_forall Cs T p = false -> canon_head Ty b = Some k ->
  stuck_ok Ty Cs Ts b.
Proof.
  intros Hf Es Ef Hb [_ He]; destruct (clauses_forall_false _ _ _ Ef) as (C & Hin & Hok & Hp).
  destruct (rsys_ents_in _ _ _ Es C Hin Hok) as (u & Hu & Efu).
  specialize (He C u Hu Hok); rewrite Hb in He; rewrite (Hf C u Hok Efu He) in Hp; discriminate.
Qed.

(** A base that is not canonical refutes readback's test. *)
Lemma stuck_of_base Ty Cs Ts b : canon_head Ty b = None -> stuck_ok Ty Cs Ts b.
Proof. intros Hb [Hc _]; exact (Hc Hb). Qed.

(** * Readback's head at sums and identity types *)

(** A neutral head is no canonical form. *)
Lemma ne_head_canon Ty e : ne_head e -> canon_head Ty e = None.
Proof. destruct Ty, e; cbn; easy. Qed.

(** A reading read back as an injection or a pair is one. *)
Lemma rb_sum_inl n A B rho delta v t A' B' : rwr (v dvar) ->
  readback n (TSum A B) rho delta v = Some t -> canon_head (TSum A' B') t = Some 4 ->
  is_rinl (v dvar) = true.
Proof.
  destruct n; cbn [readback]; [discriminate |]; intros h.
  destruct (v dvar); cbn in h; try reflexivity; try (intros [=<-]; discriminate);
    try (destruct (readback _ _ _ _ _); [intros [=<-]; discriminate | discriminate]); try discriminate.
  intros [=<-]; rewrite (ne_head_canon _ _ (proj1 (proj2 h))); discriminate.
Qed.

Lemma rb_sum_inr n A B rho delta v t A' B' : rwr (v dvar) ->
  readback n (TSum A B) rho delta v = Some t -> canon_head (TSum A' B') t = Some 5 ->
  is_rinr (v dvar) = true.
Proof.
  destruct n; cbn [readback]; [discriminate |]; intros h.
  destruct (v dvar); cbn in h; try reflexivity; try (intros [=<-]; discriminate);
    try (destruct (readback _ _ _ _ _); [intros [=<-]; discriminate | discriminate]); try discriminate.
  intros [=<-]; rewrite (ne_head_canon _ _ (proj1 (proj2 h))); discriminate.
Qed.

(** A reading that is neither injection reads back as no canonical
    form at a sum; likewise for a pair at an identity type. *)
Lemma rb_sum_other n A B rho delta v t A' B' : rwr (v dvar) ->
  is_rinl (v dvar) = false -> is_rinr (v dvar) = false ->
  readback n (TSum A B) rho delta v = Some t -> canon_head (TSum A' B') t = None.
Proof.
  destruct n; cbn [readback]; [discriminate |]; intros h.
  destruct (v dvar); cbn in h; try discriminate; try (intros _ _ [=<-]; reflexivity).
  intros _ _ [=<-]; exact (ne_head_canon _ _ (proj1 (proj2 h))).
Qed.

Lemma rb_id_pair n A a0 a1 rho delta v t A' t0 t1 : rwr (v dvar) ->
  readback n (TId A a0 a1) rho delta v = Some t -> canon_head (TId A' t0 t1) t = Some 6 ->
  is_ridpair (v dvar) = true.
Proof.
  destruct n; cbn [readback]; [discriminate |]; intros h.
  destruct (v dvar); cbn in h; try reflexivity; try (intros [=<-]; discriminate); try discriminate.
  intros [=<-]; rewrite (ne_head_canon _ _ (proj1 (proj2 h))); discriminate.
Qed.

Lemma rb_id_other n A a0 a1 rho delta v t A' t0 t1 : rwr (v dvar) ->
  is_ridpair (v dvar) = false ->
  readback n (TId A a0 a1) rho delta v = Some t -> canon_head (TId A' t0 t1) t = None.
Proof.
  destruct n; cbn [readback]; [discriminate |]; intros h.
  destruct (v dvar); cbn in h; try discriminate; try (intros _ [=<-]; reflexivity).
  intros _ [=<-]; exact (ne_head_canon _ _ (proj1 (proj2 h))).
Qed.

(** An injection or a pair reads back as one. *)
Lemma rb_sum_inl_head n A B rho delta v t x A' B' : v dvar = RInl x ->
  readback n (TSum A B) rho delta v = Some t -> canon_head (TSum A' B') t = Some 4.
Proof.
  destruct n; cbn [readback]; [discriminate |]; intros ->.
  destruct (readback _ _ _ _ _); [intros [=<-]; reflexivity | discriminate].
Qed.

Lemma rb_sum_inr_head n A B rho delta v t x A' B' : v dvar = RInr x ->
  readback n (TSum A B) rho delta v = Some t -> canon_head (TSum A' B') t = Some 5.
Proof.
  destruct n; cbn [readback]; [discriminate |]; intros ->.
  destruct (readback _ _ _ _ _); [intros [=<-]; reflexivity | discriminate].
Qed.

Lemma rb_id_pair_head n A a0 a1 rho delta v t c x A' t0 t1 : v dvar = RIdPair c x ->
  readback n (TId A a0 a1) rho delta v = Some t -> canon_head (TId A' t0 t1) t = Some 6.
Proof.
  destruct n; cbn [readback]; [discriminate |]; intros ->.
  destruct (readback _ _ _ _ _); [intros [=<-]; reflexivity | discriminate].
Qed.

(** * The steps *)

Section Step.

Variable n : nat.
Hypothesis IH : ws_at n.

(** The entries of a tube read back at the clauses are written. *)
Lemma ents_rb Cs Ty rho d T Ts : ewr rho -> vwr T ->
  rsys Cs (fun C => readback n Ty (venv (face_mgu C) (venv dshift rho)) (dcomp (face_mgu C) (dup d))
                      (vshift (face_mgu C) T)) = Some Ts ->
  ents_all Cs Ts wr.
Proof.
  wr_ih IH; intros hr hT Es C m Hin Hok.
  exact (Hrb _ _ _ _ _ (ewr_venv _ _ (ewr_venv _ _ hr)) (vwr_shift _ _ hT) (rsys_ents _ _ _ Es C m Hin Hok)).
Qed.

(** A neutral composition whose test failed is a written reading. *)
Lemma rwr_ne_com Ty A rho d r r' a Ts b :
  ewr rho -> wr b -> ents_all (nf (cshift (ccanon a))) Ts wr ->
  stuck_ok Ty (nf (cshift (ccanon a))) Ts b -> (forall e, Ty = TEl e -> wr e) ->
  ne_head (com Ty r r' (ccanon a) Ts b) -> rwr (RNe A rho d (com Ty r r' (ccanon a) Ts b)).
Proof.
  intros hr hb hs hst hT hh; cbn [rwr]; split; [| split; [exact hh | exact hr]].
  apply wr_com; assumption.
Qed.

Lemma ws_com_el_S : ws_com_el (S n).
Proof.
  pose proof IH as IH'; wr_ih IH'.
  intros ca c rho d r r' a T w h hr hT hw; cbn [vcom_el].
  destruct ca as [e | | | | | | | A rho' delta' | | | |]; cbn in h; try exact wrs_abort; try exact I.
  - destruct (rsys _ _) as [Ts |] eqn:Es; [| exact I].
    destruct (readback n (TEl c) rho (dscons r d) w) as [b |] eqn:Eb; [| exact I].
    apply Hrf; [exact hr | | exact I].
    apply wr_com; [apply stuck_of_base; reflexivity | exact (Hrb _ _ _ _ _ hr hw Eb)
                  | exact (ents_rb _ _ _ _ _ _ hr hT Es) |].
    intros e' [=<-]; exact (wr_unlift _ (wrs_wr _ h)).
  - apply Hev; apply ewr_econs; [exact hw |]; apply ewr_econs; [exact (vwr_tube _ hT) |].
    intros j; apply vwr_tube; exact (Hev _ _ _ h).
Qed.

Lemma ws_com_sum_S : ws_com_sum (S n).
Proof.
  pose proof IH as IH'; wr_ih IH'.
  intros A B rho d r r' a T w hr hT hw; cbn [vcom_sum]; pose proof (hw dvar) as hw0.
  destruct (w dvar) as [| | | | | | | | x | x | |] eqn:Ew; try exact I;
    try (destruct (clauses_forall _ T _) eqn:Ec;
         [cbn [rwr]; apply Hev; apply ewr_econs; [exact (vwr_out _ hw) |];
          apply ewr_econs; [exact (vwr_tube _ (vwr_out _ hT)) | exact hr] |]);
    repeat match goal with |- rwr (match ?x with _ => _ end) => destruct x eqn:? end; try exact I;
    (apply rwr_ne_com; [exact hr | exact (Hrb _ _ _ _ _ hr hw ltac:(eassumption))
                       | exact (ents_rb _ _ _ _ _ _ hr hT ltac:(eassumption)) | | intros ? [=] | exact I]).
  all: match goal with
       | Er : rsys _ _ = Some _, Eb : readback _ (TSum _ _) _ _ _ = Some _ |- _ =>
           first
             [ refine (stuck_of_clauses _ _ _ T _ _ is_rinl 4 _ Er Ec ltac:(eapply rb_sum_inl_head; eassumption));
               intros C u _ Ef Hc; exact (rb_sum_inl _ _ _ _ _ _ _ _ _ (hT _) Ef Hc)
             | refine (stuck_of_clauses _ _ _ T _ _ is_rinr 5 _ Er Ec ltac:(eapply rb_sum_inr_head; eassumption));
               intros C u _ Ef Hc; exact (rb_sum_inr _ _ _ _ _ _ _ _ _ (hT _) Ef Hc)
             | apply stuck_of_base; eapply rb_sum_other; [| | | exact Eb]; rewrite Ew; [exact hw0 | reflexivity ..] ]
       end.
Qed.

Lemma ws_com_id_S : ws_com_id (S n).
Proof.
  pose proof IH as IH'; wr_ih IH'.
  intros A a0 a1 rho d r r' a T w hr hT hw; cbn [vcom_id]; pose proof (hw dvar) as hw0.
  destruct (w dvar) as [| | | | | | | | | | cb x |] eqn:Ew; try exact I;
    try (destruct (clauses_forall _ T _) eqn:Ec;
         [cbn [rwr]; apply Hev; apply ewr_econs; [exact (vwr_idpath _ hw) |];
          apply ewr_econs; [exact (vwr_tube _ (vwr_idpath _ hT)) | exact hr] |]);
    repeat match goal with |- rwr (match ?x with _ => _ end) => destruct x eqn:? end; try exact I;
    (apply rwr_ne_com; [exact hr | exact (Hrb _ _ _ _ _ hr hw ltac:(eassumption))
                       | exact (ents_rb _ _ _ _ _ _ hr hT ltac:(eassumption)) | | intros ? [=] | exact I]).
  all: match goal with
       | Er : rsys _ _ = Some _, Eb : readback _ (TId _ _ _) _ _ _ = Some _ |- _ =>
           first
             [ refine (stuck_of_clauses _ _ _ T _ _ is_ridpair 6 _ Er Ec
                         ltac:(eapply rb_id_pair_head; eassumption));
               intros C u _ Ef Hc; exact (rb_id_pair _ _ _ _ _ _ _ _ _ _ _ (hT _) Ef Hc)
             | apply stuck_of_base; eapply rb_id_other; [| | exact Eb]; rewrite Ew; [exact hw0 | reflexivity] ]
       end.
Qed.
End Step.
