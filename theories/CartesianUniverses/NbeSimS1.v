(** C4's relations at [bool] and at the circle (NbePer.v,
    NbePerS1.v) under similarity (NbeSimClo.v): computations similar to
    two related ones are related, and computations to which two related
    ones are similar are related, given that all four are regular. C4's
    Norm, part (n3d6b1) (docs/plans/c4-norm.md).

    Source: Written here, following C3's NbeSimS1.v (CartesianCircle),
    on C4's [s1per], C3's [cs1], and C3's NbeSimGlue.v for the readings
    at [bool], [cnf_sim] and [rnfs_sim]. Similarity of readings is not
    symmetric, but at the readings [s1per] asks, normal forms and stuck
    compositions, it fixes the constructor on both sides, so each
    direction is an induction on [s1per], as in C3.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeSimNe.

    License: MIT. *)

From Loquat.CartesianUniverses Require Export NbeSimNe.

(** * Readings of similar computations at [bool] *)

Lemma cnf_sim c d sigma t : csim c d -> cnf c sigma t <-> cnf d sigma t.
Proof.
  intros H; split; intros (m & Hm); exists m; intros m' L;
    [rewrite <- (rnfo_sim _ _ (H m' sigma)) | rewrite (rnfo_sim _ _ (H m' sigma))]; auto.
Qed.

Lemma rnfs_sim a b : rsim a b -> rnfs a <-> rnfs b.
Proof.
  intros H; destruct a, b; simpl in H; try contradiction; try discriminate;
    split; intros X; destruct X as [X | (t' & X)]; try discriminate;
    first [left; reflexivity | right; eexists; reflexivity].
Qed.

Lemma cboolean_sim c d : csim c d -> cboolean c <-> cboolean d.
Proof.
  intros H; pose proof (fun sigma t => cnf_sim c d sigma t H) as E.
  split; intros (Hn & Hs); split.
  - intros m sigma; apply (rnfs_sim _ _ (H m sigma)), Hn.
  - intros sigma s t Ht Hc; apply E, Hs, E, Hc; exact Ht.
  - intros m sigma; apply (rnfs_sim _ _ (H m sigma)), Hn.
  - intros sigma s t Ht Hc; apply E, Hs, E, Hc; exact Ht.
Qed.

(** * The relation at [bool] *)

Lemma bool_rel_sim c c' d d' : creg c -> creg c' -> creg d -> creg d' ->
  csim c d -> csim c' d' -> bool_rel c c' <-> bool_rel d d'.
Proof.
  intros Rc Rc' Rd Rd' H H'.
  pose proof (cboolean_sim _ _ H) as B; pose proof (cboolean_sim _ _ H') as B'.
  split; intros (_ & _ & Bc & Bc' & K); (split; [assumption | split; [assumption |]]);
    (split; [apply B; exact Bc | split; [apply B'; exact Bc' |]]);
    intros sigma; destruct (K sigma) as (t & Ht & Ht'); exists t;
    (split; [apply (cnf_sim _ _ _ _ H), Ht | apply (cnf_sim _ _ _ _ H'), Ht']).
Qed.

(** * Readings of similar computations at the circle *)

Lemma crnf_sim c d t : csim c d -> crnf c t <-> crnf d t.
Proof.
  intros H; split; intros (m0 & E); exists m0; intros m L; specialize (E m L);
    pose proof (H m dvar) as S; [rewrite E in S; exact S |].
  rewrite E in S; destruct (c m dvar); simpl in S; try discriminate; try contradiction.
  rewrite S; reflexivity.
Qed.

Lemma chcom_sim c d r r' a : csim c d -> chcom c r r' a <-> chcom d r r' a.
Proof.
  intros H; split; intros (m0 & E); exists m0; intros m L;
    destruct (E m L) as (t & u & E'); pose proof (H m dvar) as S; rewrite E' in S.
  - destruct (d m dvar) as [| | | | | | r2 r2' a2 t2 u2 | |]; simpl in S; try contradiction.
    destruct S as (<- & <- & <- & _); eauto.
  - destruct (c m dvar) as [| | | | | | r2 r2' a2 t2 u2 | |]; simpl in S; try contradiction;
      try discriminate.
    destruct S as (-> & -> & -> & _); eauto.
Qed.

(** The tubes and the bases of similar computations are similar. *)
Lemma csim_tube_base c d : csim c d -> csim (chtube c) (chtube d) /\ csim (chbase c) (chbase d).
Proof.
  intros H; split; intros m s; cbv [chtube chbase]; pose proof (H m dvar) as S;
    destruct (c m dvar), (d m dvar); simpl in S; try contradiction; try discriminate;
    try reflexivity; apply S.
Qed.

(** * Coherence of similar computations *)

Lemma cs1stab_sim c d t : csim c d -> cs1stab c t <-> cs1stab d t.
Proof.
  intros H; split; intros S Ht s; pose proof (crnf_sim _ _ (s1act s t) (csim_shift s _ _ H)) as E;
    [apply E | apply E]; exact (S Ht s).
Qed.

Lemma s1stuck_sim c d r r' a : csim c d -> s1stuck c r r' a <-> s1stuck d r r' a.
Proof.
  intros H; split; intros U s E N; destruct (U s E N) as (a1 & C & Ha); exists a1;
    (split; [| exact Ha]); pose proof (chcom_sim _ _ (dsubst s r) (dsubst s r') a1 (csim_shift s _ _ H)) as F;
    [apply F | apply F]; exact C.
Qed.

(** The pairs that the coherence of similar computations relates are
    similar. *)
Lemma s1coh_sim c d r r' a : csim c d ->
  forall e e', s1coh d r r' a e e' ->
  exists f f', s1coh c r r' a f f' /\ csim f e /\ csim f' e'.
Proof.
  intros H e e' K; pose proof (fun s => csim_shift s _ _ H) as Hs;
    pose proof (fun s => csim_tube_base _ _ (Hs s)) as Ht;
    pose proof (csim_tube_base _ _ H) as (T & B).
  destruct K as [s E | s E Ha | s s' x E Ha Ha' | s s' E Ha].
  - eexists _, _; split; [apply (s1coh_diag _ _ _ _ s E) | split; [apply Hs | apply csim_shift, B]].
  - eexists _, _; split; [apply (s1coh_tube _ _ _ _ s E Ha) | split; [apply Hs | apply csim_shift, T]].
  - eexists _, _; split; [apply (s1coh_htube _ _ _ _ s s' x E Ha Ha') |].
    split; apply csim_shift; [apply (Ht s) | exact T].
  - eexists _, _; split; [apply (s1coh_hbase _ _ _ _ s s' E Ha) |].
    split; apply csim_shift; [apply (Ht s) | exact B].
Qed.

Lemma s1coh_sim_l c d r r' a : csim c d ->
  forall e e', s1coh c r r' a e e' ->
  exists f f', s1coh d r r' a f f' /\ csim e f /\ csim e' f'.
Proof.
  intros H e e' K; pose proof (fun s => csim_shift s _ _ H) as Hs;
    pose proof (fun s => csim_tube_base _ _ (Hs s)) as Ht;
    pose proof (csim_tube_base _ _ H) as (T & B).
  destruct K as [s E | s E Ha | s s' x E Ha Ha' | s s' E Ha].
  - eexists _, _; split; [apply (s1coh_diag _ _ _ _ s E) | split; [apply Hs | apply csim_shift, B]].
  - eexists _, _; split; [apply (s1coh_tube _ _ _ _ s E Ha) | split; [apply Hs | apply csim_shift, T]].
  - eexists _, _; split; [apply (s1coh_htube _ _ _ _ s s' x E Ha Ha') |].
    split; apply csim_shift; [apply (Ht s) | exact T].
  - eexists _, _; split; [apply (s1coh_hbase _ _ _ _ s s' E Ha) |].
    split; apply csim_shift; [apply (Ht s) | exact B].
Qed.

(** * The circle's inductive relation *)

Lemma s1per_sim_r c c' : s1per c c' -> forall d d', csim c d -> csim c' d' -> s1per d d'.
Proof.
  induction 1 as [c c' t Hc Hc' S S' | c c' r r' a a' Hc Hc' Ha _ IHt _ IHb _ IHl _ IHr
    _ IHk Uc _ IHk' Uc']; intros d d' Hd Hd'.
  - apply (s1per_nf _ _ t); [apply (crnf_sim c) | apply (crnf_sim c') | apply (cs1stab_sim c)
      | apply (cs1stab_sim c')]; assumption.
  - destruct (csim_tube_base _ _ Hd) as (Tt & Tb), (csim_tube_base _ _ Hd') as (Tt' & Tb').
    apply (s1per_hcom _ _ r r' a a'); [apply (chcom_sim c) | apply (chcom_sim c') | | | | | | | | |];
      try (intros; eauto using csim_shift; fail);
      [| apply (s1stuck_sim c); assumption | | apply (s1stuck_sim c'); assumption];
      intros e e' K; [destruct (s1coh_sim _ _ _ _ _ Hd _ _ K) as (f & f' & K1 & F & F')
                     | destruct (s1coh_sim _ _ _ _ _ Hd' _ _ K) as (f & f' & K1 & F & F')];
      [exact (IHk _ _ K1 _ _ F F') | exact (IHk' _ _ K1 _ _ F F')].
Qed.

Lemma s1per_sim_l d d' : s1per d d' -> forall c c', csim c d -> csim c' d' -> s1per c c'.
Proof.
  induction 1 as [d d' t Hd Hd' S S' | d d' r r' a a' Hd Hd' Ha _ IHt _ IHb _ IHl _ IHr
    _ IHk Ud _ IHk' Ud']; intros c c' Hc Hc'.
  - apply (s1per_nf _ _ t); [apply (crnf_sim _ d) | apply (crnf_sim _ d') | apply (cs1stab_sim _ d)
      | apply (cs1stab_sim _ d')]; assumption.
  - destruct (csim_tube_base _ _ Hc) as (Tt & Tb), (csim_tube_base _ _ Hc') as (Tt' & Tb').
    apply (s1per_hcom _ _ r r' a a'); [apply (chcom_sim _ d) | apply (chcom_sim _ d') | | | | | | | | |];
      try (intros; eauto using csim_shift; fail);
      [| apply (s1stuck_sim _ d); assumption | | apply (s1stuck_sim _ d'); assumption];
      intros e e' K; [destruct (s1coh_sim_l _ _ _ _ _ Hc _ _ K) as (f & f' & K1 & F & F')
                     | destruct (s1coh_sim_l _ _ _ _ _ Hc' _ _ K) as (f & f' & K1 & F & F')];
      [exact (IHk _ _ K1 _ _ F F') | exact (IHk' _ _ K1 _ _ F F')].
Qed.

Lemma s1per_sim c c' d d' : csim c d -> csim c' d' -> s1per c c' <-> s1per d d'.
Proof. intros H H'; split; intros S; [exact (s1per_sim_r _ _ S _ _ H H') | exact (s1per_sim_l _ _ S _ _ H H')]. Qed.

(** * The relation at the circle *)

Lemma s1_rel_sim c c' d d' : creg c -> creg c' -> creg d -> creg d' ->
  csim c d -> csim c' d' -> s1_rel c c' <-> s1_rel d d'.
Proof.
  intros Rc Rc' Rd Rd' H H'; split; intros (_ & _ & K); (split; [assumption | split; [assumption |]]);
    intros sigma; apply (s1per_sim _ _ _ _ (csim_shift sigma _ _ H) (csim_shift sigma _ _ H')), K.
Qed.

(** * Examples *)

(** A computation related to itself at [bool] is related to every
    regular computation it is similar to. *)
Example bool_rel_sim_refl c d : bool_rel c c -> creg d -> csim c d -> bool_rel c d.
Proof.
  intros K Rd H; pose proof K as (Rc & _).
  exact (proj1 (bool_rel_sim c c c d Rc Rc Rc Rd (csim_refl c) H) K).
Qed.
