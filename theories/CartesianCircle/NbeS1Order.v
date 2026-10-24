(** The circle's relation [cs1] of C3's completeness model (NbePerS1.v)
    under the cofinal order of Computations.v and under renaming,
    toward the laws of NbeCofinal.v, NbePerShift.v and NbePerRen.v:
    monotone computations above two related at the circle, at every
    stage ([cle1]: the coherence of [cs1] reads shifts), are related,
    and so are the renamings of two related ones. Shifting needs no law
    of its own: shifting twice is shifting by the composite up to
    pointwise equality (NbeRegular.v), along which [cs1] moves by
    similarity (NbeSimS1.v, NbePerExt.v).

    Source: Written here, for the circle's clause of NbePer.v; C2's
    files, which these serve, have no circle. The order and renaming
    keep a reading's constructor at the normal forms and stuck
    compositions that [cs1] asks, and its stability and coherence, so
    each law is an induction on [cs1].

    System: CartesianCircle. Layer: algorithms.
    Dependencies: CartesianCircle.NbePerExt.

    License: MIT. *)

From Loquat.CartesianCircle Require Export NbePerExt.

(** * The cofinal order *)

Lemma rle_hcom_inv r r' a t u b : rle (RHcom r r' a t u) b ->
  exists t' u', b = RHcom r r' a t' u' /\ vle t t' /\ vle u u'.
Proof.
  destruct b; simpl; try contradiction.
  intros (<- & <- & <- & Ht & Hu); eexists _, _; repeat split; eassumption.
Qed.

(** [cs1] reads its computations only at the stage [dvar], and their
    tubes and bases through those readings, so the order is asked only
    there: [c0le c d], each reading of [c] at [dvar] is below some
    reading of [d], and [c0mono d], [d] is monotone at [dvar]. *)
Definition c0le (c d : comp) : Prop := forall m, exists m', rle (c m dvar) (d m' dvar).
Definition c0mono (d : comp) : Prop := forall m m', m <= m' -> rle (d m dvar) (d m' dvar).

Lemma crnf_cle c d t : c0mono d -> c0le c d -> crnf c t -> crnf d t.
Proof.
  intros Md L (m0 & E); destruct (L m0) as (m1 & V0); exists m1; intros m Hm.
  rewrite (E m0 (le_n m0)) in V0; simpl in V0.
  pose proof (Md _ _ Hm) as M; rewrite V0 in M; exact M.
Qed.

Lemma chcom_cle c d r r' a : c0mono d -> c0le c d -> chcom c r r' a -> chcom d r r' a.
Proof.
  intros Md L (m0 & E); destruct (L m0) as (m1 & V0); exists m1; intros m Hm.
  destruct (E m0 (le_n m0)) as (t & u & E0); rewrite E0 in V0.
  destruct (rle_hcom_inv _ _ _ _ _ _ V0) as (t1 & u1 & E1 & _).
  pose proof (Md _ _ Hm) as M; rewrite E1 in M.
  destruct (rle_hcom_inv _ _ _ _ _ _ M) as (t2 & u2 & E2 & _); eauto.
Qed.

(** The tubes and the bases of computations in the order are in the
    order, at every stage, and monotone when the computations are. *)
Lemma vle_tube_base a b : rle a b ->
  (forall s, rle (match a with RHcom _ _ _ t _ => t s | _ => RBot end)
                 (match b with RHcom _ _ _ t _ => t s | _ => RBot end)) /\
  (forall s, rle (match a with RHcom _ _ _ _ u => u s | _ => RBot end)
                 (match b with RHcom _ _ _ _ u => u s | _ => RBot end)).
Proof.
  intros H; destruct a; simpl; try (split; intros; exact I).
  destruct (rle_hcom_inv _ _ _ _ _ _ H) as (t' & u' & -> & Ht & Hu); split; assumption.
Qed.

Lemma cmono_tube_base c : cmono c -> cmono (chtube c) /\ cmono (chbase c).
Proof. intros M; split; intros m m' Hm s; apply (vle_tube_base _ _ (M _ _ Hm dvar)). Qed.

(** The tube and the base of a regular computation are regular. *)
Lemma creg_tube_base c : creg c -> creg (chtube c) /\ creg (chbase c).
Proof.
  intros (M & V); destruct (cmono_tube_base _ M) as (Mt & Mb).
  split; (split; [assumption |]); intros m s s' Hs; unfold chtube, chbase;
    pose proof (V m dvar dvar (seq_refl _)) as V0;
    destruct (c m dvar); cbn in V0 |- *; try reflexivity;
    destruct V0 as (_ & _ & _ & Vt & Vu); auto.
Qed.

(** [cs1] asks coherence at the later stages too, so moving it along
    the order asks the order at every stage: [cle1 c d], each reading
    of [c] at a stage is below some reading of [d] there. *)
Definition cle1 (c d : comp) : Prop := forall m sigma, exists m', rle (c m sigma) (d m' sigma).

Lemma cle1_c0le c d : cle1 c d -> c0le c d.
Proof. intros L m; exact (L m dvar). Qed.

Lemma cmono_c0mono d : cmono d -> c0mono d.
Proof. intros M m m' Hm; exact (M m m' Hm dvar). Qed.

Lemma cle1_shift s c d : cle1 c d -> cle1 (comp_shift s c) (comp_shift s d).
Proof. intros L m sigma; exact (L m (dcomp sigma s)). Qed.

Lemma cle1_tube_base c d : cle1 c d -> cle1 (chtube c) (chtube d) /\ cle1 (chbase c) (chbase d).
Proof.
  intros L; split; intros m sigma; destruct (L m dvar) as (m' & V); exists m';
    apply (vle_tube_base _ _ V).
Qed.

Lemma cs1stab_cle c d t : cmono d -> cle1 c d -> cs1stab c t -> cs1stab d t.
Proof.
  intros M L S Ht s; apply (crnf_cle (comp_shift s c));
    [apply cmono_c0mono, cmono_shift, M | apply cle1_c0le, cle1_shift, L | exact (S Ht s)].
Qed.

Lemma s1stuck_cle c d r r' a : cmono d -> cle1 c d -> s1stuck c r r' a -> s1stuck d r r' a.
Proof.
  intros M L U s E N; destruct (U s E N) as (a1 & C & Ha); exists a1; split; [| exact Ha].
  apply (chcom_cle (comp_shift s c)); [apply cmono_c0mono, cmono_shift, M | apply cle1_c0le, cle1_shift, L
    | exact C].
Qed.

(** The pairs that the coherence of a computation above [c] relates are
    above those of [c]'s. *)
Lemma s1coh_cle c d r r' a : cmono d -> cle1 c d ->
  forall e e', s1coh d r r' a e e' ->
  exists f f', s1coh c r r' a f f' /\ cle1 f e /\ cle1 f' e' /\ cmono e /\ cmono e'.
Proof.
  intros M L e e' K; pose proof (fun s => cle1_shift s _ _ L) as Ls;
    pose proof (fun s => cmono_shift s _ M) as Ms;
    pose proof (cmono_tube_base _ M) as (MT & MB); pose proof (cle1_tube_base _ _ L) as (LT & LB).
  destruct K as [s E | s E Ha | s s' x E Ha Ha' | s s' E Ha].
  - eexists _, _; split; [apply (s1coh_diag _ _ _ _ s E) |].
    repeat split; [apply Ls | apply cle1_shift, LB | apply Ms | apply cmono_shift, MB].
  - eexists _, _; split; [apply (s1coh_tube _ _ _ _ s E Ha) |].
    repeat split; [apply Ls | apply cle1_shift, LT | apply Ms | apply cmono_shift, MT].
  - eexists _, _; split; [apply (s1coh_htube _ _ _ _ s s' x E Ha Ha') |].
    repeat split; [apply cle1_shift, (cle1_tube_base _ _ (Ls s)) | apply cle1_shift, LT
      | apply cmono_shift, (cmono_tube_base _ (Ms s)) | apply cmono_shift, MT].
  - eexists _, _; split; [apply (s1coh_hbase _ _ _ _ s s' E Ha) |].
    repeat split; [apply cle1_shift, (cle1_tube_base _ _ (Ls s)) | apply cle1_shift, LB
      | apply cmono_shift, (cmono_tube_base _ (Ms s)) | apply cmono_shift, MB].
Qed.

Lemma cs1_cle0 c c' : cs1 c c' ->
  forall d d', cmono d -> cmono d' -> cle1 c d -> cle1 c' d' -> cs1 d d'.
Proof.
  induction 1 as [c c' t Hc Hc' S S' | c c' r r' a a' Hc Hc' Ha _ IHt _ IHb _ IHl _ IHr
    _ IHk Uc _ IHk' Uc']; intros d d' Md Md' L L'.
  - apply (cs1_nf _ _ t); [apply (crnf_cle c) | apply (crnf_cle c') | apply (cs1stab_cle c)
      | apply (cs1stab_cle c')]; try apply cmono_c0mono; try apply cle1_c0le; assumption.
  - pose proof (cle1_tube_base _ _ L) as (LT & LB); pose proof (cle1_tube_base _ _ L') as (LT' & LB').
    pose proof (cmono_tube_base _ Md) as (MT & MB); pose proof (cmono_tube_base _ Md') as (MT' & MB').
    apply (cs1_hcom _ _ r r' a a');
      [apply (chcom_cle c); [apply cmono_c0mono | apply cle1_c0le | ]; assumption
      | apply (chcom_cle c'); [apply cmono_c0mono | apply cle1_c0le | ]; assumption | exact Ha
      | intros sigma x H; apply (IHt sigma x H) | intros sigma; apply (IHb sigma)
      | intros sigma H; apply (IHl sigma H) | intros sigma H; apply (IHr sigma H)
      | intros e e' K; destruct (s1coh_cle _ _ _ _ _ Md L _ _ K) as (f & f' & K1 & F & F' & Me & Me');
        exact (IHk _ _ K1 _ _ Me Me' F F')
      | exact (s1stuck_cle _ _ _ _ _ Md L Uc)
      | intros e e' K; destruct (s1coh_cle _ _ _ _ _ Md' L' _ _ K) as (f & f' & K1 & F & F' & Me & Me');
        exact (IHk' _ _ K1 _ _ Me Me' F F')
      | exact (s1stuck_cle _ _ _ _ _ Md' L' Uc')];
      first [apply cle1_shift; assumption | apply cmono_shift; assumption].
Qed.

Lemma cs1_cle c c' : cs1 c c' ->
  forall d d', cmono d -> cmono d' -> cle c d -> cle c' d' -> cs1 d d'.
Proof.
  intros S d d' Md Md' L L'; apply (cs1_cle0 _ _ S); [exact Md | exact Md'
    | intros m sigma; destruct (L m) as (m' & V); exists m'; apply V
    | intros m sigma; destruct (L' m) as (m' & V); exists m'; apply V].
Qed.

(** * Shifting and renaming *)

(** [cs1] moves along pointwise equality. *)
Lemma cs1_comp_eq c c' d d' : comp_eq c d -> comp_eq c' d' -> cs1 c c' -> cs1 d d'.
Proof. intros H H' S; exact (cs1_sim_r _ _ S _ _ (comp_eq_csim _ _ H) (comp_eq_csim _ _ H')). Qed.

Lemma cs1_shift_comp sigma tau c c' : creg c -> creg c' ->
  cs1 (comp_shift (dcomp sigma tau) c) (comp_shift (dcomp sigma tau) c') ->
  cs1 (comp_shift sigma (comp_shift tau c)) (comp_shift sigma (comp_shift tau c')).
Proof.
  intros R R'; apply cs1_comp_eq; apply comp_eq_sym, comp_eq_shift_comp; assumption.
Qed.

Lemma crnf_ren xi c t : crnf c t -> crnf (cren xi c) (tm_ren xi t).
Proof. intros (m0 & E); exists m0; intros m L; cbv [cren vren]; rewrite (E m L); reflexivity. Qed.

Lemma chcom_ren xi c r r' a : chcom c r r' a -> chcom (cren xi c) r r' a.
Proof.
  intros (m0 & E); exists m0; intros m L; destruct (E m L) as (t & u & E').
  cbv [cren vren]; rewrite E'; simpl; eauto.
Qed.

Lemma csim_tube_base_ren xi c sigma :
  csim (cren xi (comp_shift sigma (chtube c))) (comp_shift sigma (chtube (cren xi c))) /\
  csim (cren xi (comp_shift sigma (chbase c))) (comp_shift sigma (chbase (cren xi c))).
Proof.
  split; intros m s; cbv [cren vren comp_shift vshift chtube chbase]; destruct (c m dvar);
    apply rsim_refl.
Qed.

Lemma cs1stab_ren xi c t : cs1stab c t -> cs1stab (cren xi c) (tm_ren xi t).
Proof.
  intros S Ht s.
  assert (Ht0 : s1canon t) by (destruct Ht as [E | (r & E)]; destruct t; try discriminate;
    [left; reflexivity | right; eexists; reflexivity]).
  pose proof (crnf_ren xi _ _ (S Ht0 s)) as E.
  destruct Ht0 as [-> | (r & ->)]; [exact E |].
  cbn [s1act tm_ren] in E |- *; destruct (dsubst s r); exact E.
Qed.

Lemma s1stuck_ren xi c r r' a : s1stuck c r r' a -> s1stuck (cren xi c) r r' a.
Proof.
  intros U s E N; destruct (U s E N) as (a1 & C & Ha); exists a1; split; [| exact Ha].
  exact (chcom_ren xi _ _ _ _ C).
Qed.

(** The pairs that the coherence of a renaming relates are similar to
    the renamings of those of the computation. *)
Lemma s1coh_ren xi c r r' a e e' : s1coh (cren xi c) r r' a e e' ->
  exists f f', s1coh c r r' a f f' /\ csim (cren xi f) e /\ csim (cren xi f') e'.
Proof.
  intros K; destruct K as [s E | s E Ha | s s' x E Ha Ha' | s s' E Ha].
  - eexists _, _; split; [apply (s1coh_diag _ _ _ _ s E) |].
    split; [apply csim_refl | apply (csim_tube_base_ren xi c s)].
  - eexists _, _; split; [apply (s1coh_tube _ _ _ _ s E Ha) |].
    split; [apply csim_refl | apply (csim_tube_base_ren xi c _)].
  - eexists _, _; split; [apply (s1coh_htube _ _ _ _ s s' x E Ha Ha') |].
    split; [apply (csim_tube_base_ren xi (comp_shift s c) _) | apply (csim_tube_base_ren xi c _)].
  - eexists _, _; split; [apply (s1coh_hbase _ _ _ _ s s' E Ha) |].
    split; [apply (csim_tube_base_ren xi (comp_shift s c) _) | apply (csim_tube_base_ren xi c _)].
Qed.

Lemma cs1_ren xi c c' : cs1 c c' -> cs1 (cren xi c) (cren xi c').
Proof.
  induction 1 as [c c' t Hc Hc' S S' | c c' r r' a a' Hc Hc' Ha _ IHt _ IHb _ IHl _ IHr
    _ IHk Uc _ IHk' Uc'].
  - apply (cs1_nf _ _ (tm_ren xi t)); first [apply crnf_ren | apply cs1stab_ren]; assumption.
  - apply (cs1_hcom _ _ r r' a a'); [apply chcom_ren, Hc | apply chcom_ren, Hc' | exact Ha | | | |
      | | apply s1stuck_ren, Uc | | apply s1stuck_ren, Uc'];
      [intros; eapply (cs1_sim_r _ _ (IHt _ _ H)) | intros; eapply (cs1_sim_r _ _ (IHb _))
      | intros; eapply (cs1_sim_r _ _ (IHl _ H)) | intros; eapply (cs1_sim_r _ _ (IHr _ H)) | |];
      try apply csim_tube_base_ren;
      intros e e' K; destruct (s1coh_ren _ _ _ _ _ _ _ K) as (f & f' & K1 & F & F');
      [exact (cs1_sim_r _ _ (IHk _ _ K1) _ _ F F') | exact (cs1_sim_r _ _ (IHk' _ _ K1) _ _ F F')].
Qed.
