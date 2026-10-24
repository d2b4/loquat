(** The circle's relation [cs1] of C3's completeness model (NbePerS1.v)
    under similarity (NbeSimClo.v), toward the invariance of NbeSim.v:
    computations similar to two related at the circle are related, and
    computations to which two related ones are similar are related.

    Source: Written here, for the circle's clause of NbePer.v; C2's
    NbeSim.v, which it serves, has no circle. Similarity of readings is
    not symmetric, but at the readings [cs1] asks, normal forms and
    stuck compositions, it fixes the constructor on both sides, so each
    direction is an induction on [cs1].

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbeSimClo.

    License: MIT. *)

From Loquat.CartesianCircle Require Export NbeSimClo.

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
  - destruct (d m dvar) as [| | | | | | r2 r2' a2 t2 u2 |]; simpl in S; try contradiction.
    destruct S as (<- & <- & <- & _); eauto.
  - destruct (c m dvar) as [| | | | | | r2 r2' a2 t2 u2 |]; simpl in S; try contradiction;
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

(** * The relation at the circle *)

Lemma cs1_sim_r c c' : cs1 c c' -> forall d d', csim c d -> csim c' d' -> cs1 d d'.
Proof.
  induction 1 as [c c' t Hc Hc' S S' | c c' r r' a a' Hc Hc' Ha _ IHt _ IHb _ IHl _ IHr
    _ IHk Uc _ IHk' Uc']; intros d d' Hd Hd'.
  - apply (cs1_nf _ _ t); [apply (crnf_sim c) | apply (crnf_sim c') | apply (cs1stab_sim c)
      | apply (cs1stab_sim c')]; assumption.
  - destruct (csim_tube_base _ _ Hd) as (Tt & Tb), (csim_tube_base _ _ Hd') as (Tt' & Tb').
    apply (cs1_hcom _ _ r r' a a'); [apply (chcom_sim c) | apply (chcom_sim c') | | | | | | | | |];
      try (intros; eauto using csim_shift; fail);
      [| apply (s1stuck_sim c); assumption | | apply (s1stuck_sim c'); assumption];
      intros e e' K; [destruct (s1coh_sim _ _ _ _ _ Hd _ _ K) as (f & f' & K1 & F & F')
                     | destruct (s1coh_sim _ _ _ _ _ Hd' _ _ K) as (f & f' & K1 & F & F')];
      [exact (IHk _ _ K1 _ _ F F') | exact (IHk' _ _ K1 _ _ F F')].
Qed.

Lemma cs1_sim_l d d' : cs1 d d' -> forall c c', csim c d -> csim c' d' -> cs1 c c'.
Proof.
  induction 1 as [d d' t Hd Hd' S S' | d d' r r' a a' Hd Hd' Ha _ IHt _ IHb _ IHl _ IHr
    _ IHk Ud _ IHk' Ud']; intros c c' Hc Hc'.
  - apply (cs1_nf _ _ t); [apply (crnf_sim _ d) | apply (crnf_sim _ d') | apply (cs1stab_sim _ d)
      | apply (cs1stab_sim _ d')]; assumption.
  - destruct (csim_tube_base _ _ Hc) as (Tt & Tb), (csim_tube_base _ _ Hc') as (Tt' & Tb').
    apply (cs1_hcom _ _ r r' a a'); [apply (chcom_sim _ d) | apply (chcom_sim _ d') | | | | | | | | |];
      try (intros; eauto using csim_shift; fail);
      [| apply (s1stuck_sim _ d); assumption | | apply (s1stuck_sim _ d'); assumption];
      intros e e' K; [destruct (s1coh_sim_l _ _ _ _ _ Hc _ _ K) as (f & f' & K1 & F & F')
                     | destruct (s1coh_sim_l _ _ _ _ _ Hc' _ _ K) as (f & f' & K1 & F & F')];
      [exact (IHk _ _ K1 _ _ F F') | exact (IHk' _ _ K1 _ _ F F')].
Qed.

Lemma cs1_sim c c' d d' : csim c d -> csim c' d' -> cs1 c c' <-> cs1 d d'.
Proof. intros H H'; split; intros S; [exact (cs1_sim_r _ _ S _ _ H H') | exact (cs1_sim_l _ _ S _ _ H H')]. Qed.
