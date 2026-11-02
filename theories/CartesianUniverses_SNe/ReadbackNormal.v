(** Readback of C4-SNe's well-typed values is normal: with enough fuel,
    the readback of a value well typed at a well-formed type is a normal
    form, the readback of a small type as a code a normal code, and the
    readback of a well-formed type a normal type.

    Source: Written here, following the normal forms of
    CartesianPaths_SNe.Normalization (C1b-SNe), where they come from
    the computability predicates; here they come from the model of
    Model.v, whose well-typed readings of [bool], of the universe and
    of neutral types are normal. Readback reads its value and type at
    stages that are renamings of the current one, along the lines of
    path types, so the hypotheses are asked at renamings only, and
    reading alike along renamings (RenameReadings.v) keeps a type's head
    at each of them and the fuel enough (Fuel.v).

    System: CartesianUniverses_SNe. Layer: semantic metatheory.
    Dependencies: CartesianUniverses_SNe.Model, CartesianUniverses_SNe.Fuel,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import Lia.
From Loquat.CartesianUniverses_SNe Require Export Model Fuel.

(** * Hypotheses at renamings *)

Definition ren_wf (P : rty -> Prop) (T : tval) : Prop := forall s, dren s -> P (T s).

Definition ren_typed (T : tval) (v : val) : Prop :=
  forall s, dren s -> rtyped (T s) (v s).

(** A type reading alike along renamings has the same head at each. *)
Lemma tren_head T s : tren dvar T T -> dren s -> rtren s (T dvar) (T s).
Proof. intros HT Hs; apply HT; [exact Hs | apply seq_refl]. Qed.

Lemma dren_dshift s : dren s -> dren (dcomp s dshift).
Proof. intros Hs n; apply Hs. Qed.

(** The line of a path type, read at a renaming. *)
Lemma tline_at T s L e0 e1 :
  tren dvar T T -> dren s -> T dvar = RTPath L e0 e1 ->
  exists L' e0' e1', T (dcomp s dshift) = RTPath L' e0' e1' /\
    tline T s = L' (s 0).
Proof.
  intros HT Hs E; pose proof (tren_head T _ HT (dren_dshift _ Hs)) as H; rewrite E in H.
  unfold tline; destruct (T (dcomp s dshift)) as [| L' e0' e1' | |]; try destruct H.
  now exists L', e0', e1'.
Qed.

Lemma ren_wf_tline P T L e0 e1 :
  tren dvar T T -> T dvar = RTPath L e0 e1 ->
  ren_wf (rwf_ False P) T -> ren_wf (rwf_ False P) (tline T).
Proof.
  intros HT E H s Hs; destruct (tline_at T s L e0 e1 HT Hs E) as (L' & e0' & e1' & E' & ->).
  specialize (H _ (dren_dshift _ Hs)); rewrite E' in H; apply H.
Qed.

Lemma ren_wf_tline' T L e0 e1 :
  tren dvar T T -> T dvar = RTPath L e0 e1 -> ren_wf rwf T -> ren_wf rwf (tline T).
Proof.
  intros HT E H s Hs; destruct (tline_at T s L e0 e1 HT Hs E) as (L' & e0' & e1' & E' & ->).
  specialize (H _ (dren_dshift _ Hs)); rewrite E' in H; apply H.
Qed.

Lemma ren_typed_vline T v L e0 e1 :
  tren dvar T T -> T dvar = RTPath L e0 e1 -> ren_typed T v -> ren_typed (tline T) (vline v).
Proof.
  intros HT E H s Hs; destruct (tline_at T s L e0 e1 HT Hs E) as (L' & e0' & e1' & E' & ->).
  specialize (H _ (dren_dshift _ Hs)); rewrite E' in H; unfold vline.
  destruct (v (dcomp s dshift)) as [| f |]; simpl in H; try contradiction.
  apply (proj2 (proj2 H)).
Qed.

(** The endpoints of a path type, read at a renaming. *)
Lemma ren_end T L e0 e1 s :
  tren dvar T T -> T dvar = RTPath L e0 e1 -> dren s ->
  exists L' e0' e1', T s = RTPath L' e0' e1'.
Proof.
  intros HT E Hs; pose proof (tren_head T _ HT Hs) as H; rewrite E in H.
  destruct (T s) as [| L' e0' e1' | |]; try destruct H; eauto.
Qed.

Lemma ren_wf_tend r T L e0 e1 :
  tren dvar T T -> T dvar = RTPath L e0 e1 -> ren_wf rwf T -> ren_wf rwf (tend r T).
Proof.
  intros HT E H s Hs; destruct (ren_end T L e0 e1 s HT E Hs) as (L' & e0' & e1' & E').
  specialize (H _ Hs); unfold tend; rewrite E' in *; apply H.
Qed.

Lemma ren_typed_vend0 T L e0 e1 :
  tren dvar T T -> T dvar = RTPath L e0 e1 -> ren_wf rwf T -> ren_typed (tend d0 T) (vend0 T).
Proof.
  intros HT E H s Hs; destruct (ren_end T L e0 e1 s HT E Hs) as (L' & e0' & e1' & E').
  specialize (H _ Hs); unfold tend, vend0; rewrite E' in *; apply H.
Qed.

Lemma ren_typed_vend1 T L e0 e1 :
  tren dvar T T -> T dvar = RTPath L e0 e1 -> ren_wf rwf T -> ren_typed (tend d1 T) (vend1 T).
Proof.
  intros HT E H s Hs; destruct (ren_end T L e0 e1 s HT E Hs) as (L' & e0' & e1' & E').
  specialize (H _ Hs); unfold tend, vend1; rewrite E' in *; apply H.
Qed.

(** * Readback is normal *)

Lemma readback_nf_all n :
  (forall T v, tren dvar T T -> vren dvar v v -> ren_wf rwf T -> ren_typed T v ->
     fuel T v <= n -> nf (readback n T v)) /\
  (forall T, tren dvar T T -> ren_wf rwf0 T -> tfuel T <= n -> nf (readback_code n T)).
Proof.
  induction n as [| n IH]; [unfold fuel, tfuel; split; intros; lia |].
  split; [intros T v HT Hv HW Hty Hn | intros T HT HW Hn]; unfold fuel, tfuel in *; simpl.
  - pose proof (HW _ dren_id) as HW0; pose proof (Hty _ dren_id) as Hty0.
    destruct (T dvar) as [| L e0 e1 | |] eqn:E.
    + unfold rtyped in Hty0; simpl in Hty0; destruct (v dvar); simpl in *; try contradiction.
      apply nfb_nf, Hty0.
    + apply nf_plam, IH; eauto using tline_ren, vline_ren, ren_wf_tline', ren_typed_vline;
        rewrite rdepth_tline, vdepth_vline, E by auto; simpl in *;
        pose proof (vdepth_rapp (v dvar)); lia.
    + apply IH; auto using vdecode_ren.
      * intros s Hs; pose proof (tren_head T _ HT Hs) as H; rewrite E in H.
        specialize (Hty _ Hs); destruct (T s); try contradiction.
        apply rtyped_U_decode, Hty.
      * unfold vdecode; simpl in *; pose proof (rdepth_decode (v dvar)); lia.
    + unfold rtyped in Hty0; simpl in Hty0; destruct (v dvar); simpl in *; try contradiction.
      apply nf_ne, Hty0.
  - pose proof (HW _ dren_id) as HW0.
    destruct (T dvar) as [| L e0 e1 | |] eqn:E.
    + apply nf_cbool.
    + assert (HW' : ren_wf rwf T) by (intros s Hs; apply rwf0_rwf, HW, Hs).
      assert (HL : S (rdepth (tline T dvar)) <= rdepth (RTPath L e0 e1)) by
        (rewrite rdepth_tline, E by auto; simpl; lia).
      assert (H0 : S (rdepth (tend d0 T dvar) + vdepth (vend0 T dvar))
                   <= rdepth (RTPath L e0 e1)) by (unfold tend, vend0; rewrite E; simpl; lia).
      assert (H1 : S (rdepth (tend d1 T dvar) + vdepth (vend1 T dvar))
                   <= rdepth (RTPath L e0 e1)) by (unfold tend, vend1; rewrite E; simpl; lia).
      simpl in Hn; apply nf_cpath; [apply (proj2 IH) | apply (proj1 IH) | apply (proj1 IH)];
        auto using tline_ren, tend_ren, vend0_ren, vend1_ren; try (simpl in *; lia);
        first [exact (ren_wf_tline _ T L e0 e1 HT E HW)
          | exact (ren_wf_tend _ T L e0 e1 HT E HW')
          | exact (ren_typed_vend0 T L e0 e1 HT E HW')
          | exact (ren_typed_vend1 T L e0 e1 HT E HW')].
    + destruct HW0.
    + apply nf_ne, HW0.
Qed.

Lemma readback_ty_nfty_ren n T :
  tren dvar T T -> ren_wf rwf T -> tfuel T <= n -> nfty (readback_ty n T).
Proof.
  revert T; induction n as [| n IH]; intros T HT HW Hn; simpl; [apply nfty_bool |].
  pose proof (HW _ dren_id) as HW0; unfold tfuel in Hn.
  destruct (T dvar) as [| L e0 e1 | |] eqn:E.
  - apply nfty_bool.
  - apply nfty_path; [apply IH | apply (readback_nf_all n) | apply (readback_nf_all n)];
      eauto using tline_ren, tend_ren, vend0_ren, vend1_ren, ren_wf_tline', ren_wf_tend,
        ren_typed_vend0, ren_typed_vend1;
      unfold tfuel, fuel, tend, vend0, vend1; try rewrite rdepth_tline by auto;
      rewrite E; simpl in *; lia.
  - apply nfty_U.
  - apply nfty_El, HW0.
Qed.

(** * At every stage *)

Theorem readback_nf n T v :
  tren dvar T T -> vren dvar v v -> wf T -> typed T v -> fuel T v <= n ->
  nf (readback n T v).
Proof. intros HT Hv HW Hty; apply (readback_nf_all n); auto; intros s _; auto. Qed.

Theorem readback_ty_nfty n T : tren dvar T T -> wf T -> tfuel T <= n -> nfty (readback_ty n T).
Proof. intros HT HW; apply readback_ty_nfty_ren; auto; intros s _; auto. Qed.

(** * At a later stage *)

Lemma tren_tshift c c' T T' s s' :
  tren c T T' -> seq (dcomp s' c) (dcomp c' s) -> tren c' (tshift s T) (tshift s' T').
Proof.
  intros H Hs u u' c'' Hc'' Hu; unfold tshift; apply H; [exact Hc'' |].
  intros k; unfold dcomp at 1 3; rewrite !dsubst_dcomp.
  unfold dcomp; rewrite <- (seq_ren u u' c' c'' (s k) Hu); f_equal; apply Hs.
Qed.

Lemma vren_vshift c c' v v' s s' :
  vren c v v' -> seq (dcomp s' c) (dcomp c' s) -> vren c' (vshift s v) (vshift s' v').
Proof.
  intros H Hs u u' c'' Hc'' Hu; unfold vshift; apply H; [exact Hc'' |].
  intros k; unfold dcomp at 1 3; rewrite !dsubst_dcomp.
  unfold dcomp; rewrite <- (seq_ren u u' c' c'' (s k) Hu); f_equal; apply Hs.
Qed.

(** Readback at stage [σ], with the fuel of the readings at [σ], as
    the neutral case of [if] reads back its motive and branches
    (Domain.v's [ifneu]). *)
Theorem readback_nf_shift n T v sigma :
  trel T T -> vrel v v -> tren dvar T T -> vren dvar v v -> wf T -> typed T v ->
  S (rdepth (T sigma) + vdepth (v sigma)) <= n -> nf (readback n (tshift sigma T) (vshift sigma v)).
Proof.
  intros HT Hv HTr Hvr HW Hty Hn; apply readback_nf.
  - apply tren_tshift with dvar; [exact HTr | apply seq_sym, seq_ren_id].
  - apply vren_vshift with dvar; [exact Hvr | apply seq_sym, seq_ren_id].
  - intros s; apply HW.
  - intros s; apply Hty.
  - unfold fuel, tshift, vshift.
    rewrite (rdepth_rteq _ _ (HT _ _ (dcomp_id_l sigma))),
      (vdepth_req _ _ (Hv _ _ (dcomp_id_l sigma))); exact Hn.
Qed.

Theorem readback_ty_nfty_shift n T sigma :
  trel T T -> tren dvar T T -> wf T -> S (rdepth (T sigma)) <= n ->
  nfty (readback_ty n (tshift sigma T)).
Proof.
  intros HT HTr HW Hn; apply readback_ty_nfty.
  - apply tren_tshift with dvar; [exact HTr | apply seq_sym, seq_ren_id].
  - intros s; apply HW.
  - unfold tfuel, tshift; rewrite (rdepth_rteq _ _ (HT _ _ (dcomp_id_l sigma))); exact Hn.
Qed.
