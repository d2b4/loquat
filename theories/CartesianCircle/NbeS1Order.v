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

Lemma crnf_cle c d t : cmono d -> cle c d -> crnf c t -> crnf d t.
Proof.
  intros Md L (m0 & E); destruct (L m0) as (m1 & V); exists m1; intros m Hm.
  pose proof (V dvar) as V0; rewrite (E m0 (le_n m0)) in V0; simpl in V0.
  pose proof (Md _ _ Hm dvar) as M; rewrite V0 in M; exact M.
Qed.

Lemma chcom_cle c d r r' a : cmono d -> cle c d -> chcom c r r' a -> chcom d r r' a.
Proof.
  intros Md L (m0 & E); destruct (L m0) as (m1 & V); exists m1; intros m Hm.
  destruct (E m0 (le_n m0)) as (t & u & E0).
  pose proof (V dvar) as V0; rewrite E0 in V0.
  destruct (rle_hcom_inv _ _ _ _ _ _ V0) as (t1 & u1 & E1 & _).
  pose proof (Md _ _ Hm dvar) as M; rewrite E1 in M.
  destruct (rle_hcom_inv _ _ _ _ _ _ M) as (t2 & u2 & E2 & _); eauto.
Qed.

(** The tubes and the bases of computations in the order are in the
    order, and monotone when the computations are. *)
Lemma vle_tube_base a b : rle a b ->
  (forall s, rle (match a with RHcom _ _ _ t _ => t s | _ => RBot end)
                 (match b with RHcom _ _ _ t _ => t s | _ => RBot end)) /\
  (forall s, rle (match a with RHcom _ _ _ _ u => u s | _ => RBot end)
                 (match b with RHcom _ _ _ _ u => u s | _ => RBot end)).
Proof.
  intros H; destruct a; simpl; try (split; intros; exact I).
  destruct (rle_hcom_inv _ _ _ _ _ _ H) as (t' & u' & -> & Ht & Hu); split; assumption.
Qed.

Lemma cle_tube_base c d : cle c d -> cle (ctube c) (ctube d) /\ cle (cbase c) (cbase d).
Proof.
  intros L; split; intros m; destruct (L m) as (m' & V); exists m'; intros s;
    apply (vle_tube_base _ _ (V dvar)).
Qed.

Lemma cmono_tube_base c : cmono c -> cmono (ctube c) /\ cmono (cbase c).
Proof.
  intros M; split; intros m m' Hm s; apply (vle_tube_base _ _ (M _ _ Hm dvar)).
Qed.

Lemma cs1_cle c c' : cs1 c c' ->
  forall d d', cmono d -> cmono d' -> cle c d -> cle c' d' -> cs1 d d'.
Proof.
  induction 1 as [c c' t Hc Hc' | c c' r r' a a' Hc Hc' Ha _ IHt _ IHb _ IHl _ IHr];
    intros d d' Md Md' L L'.
  - apply (cs1_nf _ _ t); [apply (crnf_cle c) | apply (crnf_cle c')]; assumption.
  - destruct (cle_tube_base _ _ L) as (Lt & Lb), (cle_tube_base _ _ L') as (Lt' & Lb').
    destruct (cmono_tube_base _ Md) as (Mt & Mb), (cmono_tube_base _ Md') as (Mt' & Mb').
    apply (cs1_hcom _ _ r r' a a'); [apply (chcom_cle c) | apply (chcom_cle c') | | | | |];
      intros; eauto; [eapply IHt | eapply IHb | eapply IHl | eapply IHr];
      eauto using cle_shift, cmono_shift.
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
  csim (cren xi (comp_shift sigma (ctube c))) (comp_shift sigma (ctube (cren xi c))) /\
  csim (cren xi (comp_shift sigma (cbase c))) (comp_shift sigma (cbase (cren xi c))).
Proof.
  split; intros m s; cbv [cren vren comp_shift vshift ctube cbase]; destruct (c m dvar);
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
