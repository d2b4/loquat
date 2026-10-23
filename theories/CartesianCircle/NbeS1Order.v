(** The circle's relation [cs1] of C3's completeness model (NbePer.v)
    under the cofinal order of Computations.v and under renaming,
    toward the laws of NbeCofinal.v, NbePerShift.v and NbePerRen.v:
    monotone computations above two related at the circle are related,
    and so are the renamings of two related ones. Shifting needs no law
    of its own: shifting twice is shifting by the composite up to
    pointwise equality (NbeRegular.v), along which [cs1] moves by
    similarity (NbeSimS1.v, NbePerExt.v).

    Source: Written here, for the circle's clause of NbePer.v; C2's
    files, which these serve, have no circle. The order and renaming
    keep a reading's constructor at the normal forms and stuck
    compositions that [cs1] asks, so each law is an induction on
    [cs1].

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

Lemma c0le_tube_base c d tau : c0le c d ->
  c0le (comp_shift tau (chtube c)) (comp_shift tau (chtube d)) /\
  c0le (comp_shift tau (chbase c)) (comp_shift tau (chbase d)).
Proof.
  intros L; split; intros m; destruct (L m) as (m' & V); exists m';
    apply (vle_tube_base _ _ V).
Qed.

Lemma c0mono_tube_base c tau : c0mono c ->
  c0mono (comp_shift tau (chtube c)) /\ c0mono (comp_shift tau (chbase c)).
Proof. intros M; split; intros m m' Hm; apply (vle_tube_base _ _ (M _ _ Hm)). Qed.

Lemma cmono_tube_base c : cmono c -> cmono (chtube c) /\ cmono (chbase c).
Proof. intros M; split; intros m m' Hm s; apply (vle_tube_base _ _ (M _ _ Hm dvar)). Qed.

Lemma cs1_cle0 c c' : cs1 c c' ->
  forall d d', c0mono d -> c0mono d' -> c0le c d -> c0le c' d' -> cs1 d d'.
Proof.
  induction 1 as [c c' t Hc Hc' | c c' r r' a a' Hc Hc' Ha _ IHt _ IHb _ IHl _ IHr];
    intros d d' Md Md' L L'.
  - apply (cs1_nf _ _ t); [apply (crnf_cle c) | apply (crnf_cle c')]; assumption.
  - pose proof (fun tau => c0le_tube_base _ _ tau L) as Lt.
    pose proof (fun tau => c0le_tube_base _ _ tau L') as Lt'.
    pose proof (fun tau => c0mono_tube_base _ tau Md) as Mt.
    pose proof (fun tau => c0mono_tube_base _ tau Md') as Mt'.
    apply (cs1_hcom _ _ r r' a a');
      [apply (chcom_cle c); assumption | apply (chcom_cle c'); assumption | exact Ha
      | intros sigma x H; apply (IHt sigma x H) | intros sigma; apply (IHb sigma)
      | intros sigma H; apply (IHl sigma H) | intros sigma H; apply (IHr sigma H)];
      first [apply Lt | apply Lt' | apply Mt | apply Mt'].
Qed.

Lemma cs1_cle c c' : cs1 c c' ->
  forall d d', cmono d -> cmono d' -> cle c d -> cle c' d' -> cs1 d d'.
Proof.
  intros S d d' Md Md' L L'; apply (cs1_cle0 _ _ S);
    [intros m m' Hm; apply Md, Hm | intros m m' Hm; apply Md', Hm
    | intros m; destruct (L m) as (m' & V); exists m'; apply V
    | intros m; destruct (L' m) as (m' & V); exists m'; apply V].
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

Lemma cs1_ren xi c c' : cs1 c c' -> cs1 (cren xi c) (cren xi c').
Proof.
  induction 1 as [c c' t Hc Hc' | c c' r r' a a' Hc Hc' Ha _ IHt _ IHb _ IHl _ IHr].
  - apply (cs1_nf _ _ (tm_ren xi t)); apply crnf_ren; assumption.
  - apply (cs1_hcom _ _ r r' a a'); [apply chcom_ren, Hc | apply chcom_ren, Hc' | exact Ha | | | |];
      intros; [eapply (cs1_sim_r _ _ (IHt _ _ H)) | eapply (cs1_sim_r _ _ (IHb _))
              | eapply (cs1_sim_r _ _ (IHl _ H)) | eapply (cs1_sim_r _ _ (IHr _ H))];
      apply csim_tube_base_ren.
Qed.
