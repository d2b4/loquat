(** C4's gluing relation (Gluing.v) is closed under renaming of term
    variables into a well-formed context: a term or a type glued to a
    closure stays glued, renamed, to the closure at the renamed
    environment. The clauses at Π and Σ hold at every renaming already.
    Part (n4b) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, following C3's GluingRenaming.v and
    GluingTypesRen.v (CartesianCircle), at the relation's levels, as
    GluingExt.v is, with the reading [tyof] renamed by [nbety_ren]
    (NfOfNbe.v) and [nf_of_ren] (NfOfRen.v).

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingExt, CartesianUniverses.NfOfNbe,
    CartesianUniverses.NfOfRen, CartesianUniverses.NbeRenLaws,
    CartesianUniverses.NbeRegular, CartesianUniverses.NbeExtReadings,
    CartesianUniverses.EvalRen, CartesianUniverses.RenLaws,
    CartesianUniverses.Renaming, CartesianUniverses.ContextLaws,
    CartesianUniverses.DimStability, CartesianUniverses.SyntaxLaws,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export GluingExt.
From Loquat.CartesianUniverses Require Import NfOfNbe NfOfRen NbeRenLaws NbeRegular NbeExtReadings
  EvalRen RenLaws Renaming ContextLaws DimStability SyntaxLaws.
Import ListNotations.

(** * Readings *)

Lemma gs1_head_ren xi t : gs1_head t -> gs1_head (tm_ren xi t).
Proof.
  destruct t; cbn; try easy.
  match goal with |- context [ty_ren _ ?A] => destruct A; cbn; easy end.
Qed.

(** The clause at the circle, by induction on it. *)
Lemma gs1_ren Delta u a : gs1 Delta u a -> forall xi Delta',
  ren_ok xi Delta Delta' -> wf_ctx [] Delta' -> gs1 Delta' (tm_ren xi u) (rd_ren xi a).
Proof.
  induction 1 as [Delta u Hu | Delta u t Ht Hu | Delta u r r' c t w t' b Hc Hu _ IHt _ IHw];
    intros xi Delta' Hxi HD; cbn [rd_ren].
  - exact (gs1_bot _ _ (has_ty_ren _ _ _ _ _ _ Hxi HD Hu)).
  - exact (gs1_nf _ _ _ (gs1_head_ren xi _ Ht) (nf_of_ren _ _ _ _ _ _ Hxi HD Hu)).
  - apply (gs1_hcom _ _ _ _ _ _ _ (tm_ren xi t') (tm_ren xi b) Hc
      (tm_eq_ren _ _ _ _ _ _ _ Hxi HD Hu)).
    + intros sigma Hs; rewrite tm_dsubst_ren.
      exact (IHt sigma Hs xi _ (ren_ok_dsubst sigma _ _ _ (ren_ok_dshift _ _ _ Hxi))
        (wf_ctx_dsubst sigma _ (wf_ctx_dshift _ _ HD))).
    + intros sigma; rewrite tm_dsubst_ren.
      exact (IHw sigma xi _ (ren_ok_dsubst sigma _ _ _ Hxi) (wf_ctx_dsubst sigma _ HD)).
Qed.

Lemma rnormal_ren xi a : rnormal a -> rnormal (rd_ren xi a).
Proof. destruct a; cbn; easy. Qed.

Lemma gnf_ren xi Gamma Delta T u c : ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
  gnf Gamma T u c -> gnf Delta (ty_ren xi T) (tm_ren xi u) (cren xi c).
Proof.
  intros Hxi HD H m; destruct (H m) as [Hn Ht]; split; [exact (rnormal_ren xi _ Hn) |].
  intros t Hr; unfold cren, vren in Hr; rewrite rnfo_ren in Hr.
  destruct (rnfo (c m dvar)) as [t0 |]; cbn in Hr; [| discriminate].
  injection Hr as <-; exact (nf_of_ren _ _ _ _ _ _ Hxi HD (Ht t0 eq_refl)).
Qed.

Lemma tyof_ren xi A rho delta Gamma Delta T : ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
  tyof A rho delta Gamma T -> tyof A (cenv_ren xi rho) delta Delta (ty_ren xi T).
Proof.
  intros Hxi HD (N & (m & Hm) & HN & Hb); exists (ty_ren xi N); split; [| split].
  - exists m; change (readback_ty m A (renv xi (cat rho m)) delta = Some (ty_ren xi N)).
    rewrite readback_ty_renv, Hm; reflexivity.
  - exact (proj1 (proj2 (proj2 nf_of_ren_all)) _ _ _ HN _ _ Hxi HD).
  - exact (nbety_ren _ _ _ _ _ Hxi (nfty_of_wf _ _ _ HN) Hb).
Qed.

(** * The clauses *)

Definition gl_ren_at (k : nat) : Prop :=
  forall xi A rho delta Gamma Delta u c, ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
  gl k A rho delta Gamma u c -> gl k A (cenv_ren xi rho) delta Delta (tm_ren xi u) (cren xi c).

Definition gty_ren_at (k : nat) : Prop :=
  forall xi A rho delta Gamma Delta T, ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
  gty k A rho delta Gamma T -> gty k A (cenv_ren xi rho) delta Delta (ty_ren xi T).

Section Clauses.
  Variable n : nat.
  Hypothesis IHm : forall k, k < n -> gl_ren_at k.
  Hypothesis IHt : forall k, k < n -> gty_ren_at k.

  Lemma gtm_at_ren xi A rho delta Gamma Delta T u c :
    ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
    gtm_at n glevel_at A rho delta Gamma T u c ->
    gtm_at n glevel_at A (cenv_ren xi rho) delta Delta (ty_ren xi T) (tm_ren xi u) (cren xi c).
  Proof.
    intros Hxi HD; destruct A as [| A1 A2 | A1 A2 | A1 a0 a1 | a T1 f B | | l | t]; cbn [gtm_at].
    - exact (gnf_ren _ _ _ TBool _ _ Hxi HD).
    - intros H k Hk zeta D' Hz HD' b x Hx Hb.
      assert (Er := ceenv_ren_comp zeta xi rho).
      pose proof (H k Hk _ D' (ren_ok_comp _ _ _ _ _ Hxi Hz) HD' b x Hx
        (gl_ext k _ _ _ _ _ _ _ _ _ Er (seq_refl _) (comp_eq_refl x) Hb)) as R.
      rewrite tm_ren_comp.
      exact (gl_ext k _ _ _ _ _ _ _ _ _ (ceenv_ccons _ _ _ _ (comp_eq_refl x) (ceenv_sym _ _ Er))
        (seq_refl _) (comp_eq_app _ _ _ _ (comp_eq_sym _ _ (comp_eq_ren_comp _ _ _)) (comp_eq_refl x)) R).
    - intros H k Hk; destruct (H k Hk) as [H1 H2]; split.
      + exact (gl_ext k _ _ _ _ _ _ _ _ _ (ceenv_refl _) (seq_refl _) (comp_eq_ren_fst _ _)
          (IHm k Hk _ _ _ _ _ _ _ _ Hxi HD H1)).
      + refine (gl_ext k _ _ _ _ _ _ _ _ _ _ (seq_refl _) (comp_eq_ren_snd _ _)
          (IHm k Hk _ _ _ _ _ _ _ _ Hxi HD H2)).
        intros [| j]; [exact (comp_eq_ren_fst _ _) | apply comp_eq_refl].
    - intros H k Hk r.
      exact (gl_ext k _ _ _ _ _ _ _ _ _ (ceenv_refl _) (seq_refl _) (comp_eq_ren_papp _ _ _)
        (IHm k Hk _ _ _ _ _ _ _ _ Hxi HD (H k Hk r))).
    - destruct (decide [] (csubst delta a)).
      + intros H k Hk; exact (IHm k Hk _ _ _ _ _ _ _ _ Hxi HD (H k Hk)).
      + intros (a' & T' & f' & B' & E & H).
        exists a', (ty_ren xi T'), (tm_ren xi f'), (ty_ren xi B'); split;
          [exact (ty_eq_ren _ _ _ _ _ _ Hxi HD E) |].
        intros k Hk.
        exact (gl_ext k _ _ _ _ _ _ _ _ _ (ceenv_refl _) (seq_refl _) (comp_eq_ren_unglue _ _ _ _ _ _)
          (IHm k Hk _ _ _ _ _ _ _ _ Hxi HD (H k Hk))).
    - intros H m; exact (gs1_ren _ _ _ (H m) _ _ Hxi HD).
    - intros (H1 & H2 & H3); split; [| split].
      + intros m t Ht.
        change (readback m (TU l) (renv xi (cat rho m)) delta (vren xi (c m)) = Some t) in Ht.
        rewrite readback_vren in Ht.
        destruct (readback m (TU l) (cat rho m) delta (c m)) as [t0 |] eqn:E; cbn in Ht; [| discriminate].
        injection Ht as <-; exact (nf_of_ren _ _ _ _ _ _ Hxi HD (H1 m t0 E)).
      + intros A' delta' Hc k Hk.
        exact (gty_ext k _ _ _ _ _ _ _ (ceenv_sym _ _ (ceenv_code_ren _ _ _)) (seq_refl _)
          (IHt k Hk _ _ _ _ _ _ _ Hxi HD (H2 _ _ (proj1 (ccode_ren _ _ _ _ _) Hc) k Hk))).
      + intros e He; destruct (ccne_ren_inv _ _ _ _ He) as (e0 & He0 & ->).
        rewrite unlift_ren.
        exact (proj1 (proj2 (proj2 nf_of_ren_all)) _ _ _ (H3 e0 He0) _ _ Hxi HD).
    - assert (Ee := comp_eq_ren_eval xi t rho delta).
      intros [H1 H2]; split.
      + intros A' delta1 Hc k Hk.
        destruct (ccode_ext _ _ _ _ _ (comp_eq_sym _ _ Ee) Hc) as (delta2 & Hd & S).
        refine (gl_ext k _ _ _ _ _ _ _ _ _ _ (seq_sym _ _ S) (comp_eq_refl _)
          (IHm k Hk _ _ _ _ _ _ _ _ Hxi HD (H1 _ _ (proj1 (ccode_ren _ _ _ _ _) Hd) k Hk))).
        eapply ceenv_trans; [exact (ceenv_sym _ _ (ceenv_code_ren _ _ _)) | exact (ceenv_code _ _ _ Ee)].
      + intros e He; destruct (ccne_ren_inv _ _ _ _ (ccne_ext _ _ _ _ (comp_eq_sym _ _ Ee) He))
          as (e0 & He0 & _).
        exact (gnf_ren _ _ _ _ _ _ Hxi HD (H2 e0 He0)).
  Qed.

  Lemma gtp_at_ren xi A rho delta Gamma Delta T :
    ren_ok xi Gamma Delta -> wf_ctx [] Delta ->
    gtp_at n glevel_at A rho delta Gamma T ->
    gtp_at n glevel_at A (cenv_ren xi rho) delta Delta (ty_ren xi T).
  Proof.
    intros Hxi HD; destruct A as [| A1 A2 | A1 A2 | A1 a0 a1 | a T1 f B | | l | t]; cbn [gtp_at].
    2, 3: intros (T1 & T2 & E & H); exists (ty_ren xi T1), (ty_ren (up_ren xi) T2);
        split; [exact (ty_eq_ren _ _ _ _ _ _ Hxi HD E) |];
        intros k Hk zeta D' Hz HD';
        assert (Er := ceenv_ren_comp zeta xi rho);
        destruct (H k Hk _ D' (ren_ok_comp _ _ _ _ _ Hxi Hz) HD') as [H1 H2]; split;
        [ rewrite ty_ren_comp;
          exact (gty_ext k _ _ _ _ _ _ _ (ceenv_sym _ _ Er) (seq_refl _) H1)
        | intros b x Hx Hb; rewrite ty_ren_up_comp;
          exact (gty_ext k _ _ _ _ _ _ _ (ceenv_ccons _ _ _ _ (comp_eq_refl x) (ceenv_sym _ _ Er))
            (seq_refl _)
            (H2 b x Hx (gl_ext k _ _ _ _ _ _ _ _ _ Er (seq_refl _) (comp_eq_refl x) Hb))) ].
    - exact (fun H => H).
    - intros (T1 & t0 & t1 & E & H).
      exists (ty_ren xi T1), (tm_ren xi t0), (tm_ren xi t1); split;
        [exact (ty_eq_ren _ _ _ _ _ _ Hxi HD E) |].
      intros k Hk; destruct (H k Hk) as (HL & H0 & H1); split; [| split].
      + intros r; rewrite <- ty_ren_dsubst1; exact (IHt k Hk _ _ _ _ _ _ _ Hxi HD (HL r)).
      + exact (gl_ext k _ _ _ _ _ _ _ _ _ (ceenv_refl _) (seq_refl _) (comp_eq_ren_eval _ _ _ _)
          (IHm k Hk _ _ _ _ _ _ _ _ Hxi HD H0)).
      + exact (gl_ext k _ _ _ _ _ _ _ _ _ (ceenv_refl _) (seq_refl _) (comp_eq_ren_eval _ _ _ _)
          (IHm k Hk _ _ _ _ _ _ _ _ Hxi HD H1)).
    - destruct (decide [] (csubst delta a)).
      + intros H k Hk; exact (IHt k Hk _ _ _ _ _ _ _ Hxi HD (H k Hk)).
      + intros (a' & T' & f' & B' & E & H).
        exists a', (ty_ren xi T'), (tm_ren xi f'), (ty_ren xi B'); split;
          [exact (ty_eq_ren _ _ _ _ _ _ Hxi HD E) |].
        intros k Hk; destruct (H k Hk) as [HB HF]; split; [exact (IHt k Hk _ _ _ _ _ _ _ Hxi HD HB) |].
        intros sigma Hs; destruct (HF sigma Hs) as [HT Hf].
        assert (Hz := ren_ok_dsubst sigma _ _ _ Hxi); assert (HD1 := wf_ctx_dsubst sigma _ HD).
        rewrite ty_dsubst_ren, tm_dsubst_ren; split.
        * exact (IHt k Hk _ _ _ _ _ _ _ Hz HD1 HT).
        * exact (gl_ext k _ _ _ _ _ _ _ _ _ (ceenv_refl _) (seq_refl _) (comp_eq_ren_eval _ _ _ _)
            (IHm k Hk _ _ _ _ _ _ _ _ Hz HD1 Hf)).
    - exact (fun H => H).
    - exact (fun H => H).
    - assert (Ee := comp_eq_ren_eval xi t rho delta).
      intros H A' delta1 Hc k Hk.
      destruct (ccode_ext _ _ _ _ _ (comp_eq_sym _ _ Ee) Hc) as (delta2 & Hd & S).
      refine (gty_ext k _ _ _ _ _ _ _ _ (seq_sym _ _ S)
        (IHt k Hk _ _ _ _ _ _ _ Hxi HD (H _ _ (proj1 (ccode_ren _ _ _ _ _) Hd) k Hk))).
      eapply ceenv_trans; [exact (ceenv_sym _ _ (ceenv_code_ren _ _ _)) | exact (ceenv_code _ _ _ Ee)].
  Qed.
End Clauses.

(** * Renaming *)

Theorem gl_ren_all n : gl_ren_at n /\ gty_ren_at n.
Proof.
  induction n as [n IH] using (well_founded_induction Wf_nat.lt_wf).
  assert (IHm : forall k, k < n -> gl_ren_at k) by (intros k Hk; exact (proj1 (IH k Hk))).
  assert (IHt : forall k, k < n -> gty_ren_at k) by (intros k Hk; exact (proj2 (IH k Hk))).
  split.
  - intros xi A rho delta Gamma Delta u c Hxi HD H.
    apply gl_iff in H; apply gl_iff; destruct H as (T & Hu & H).
    exists (ty_ren xi T); split; [exact (has_ty_ren _ _ _ _ _ _ Hxi HD Hu) |].
    intros sigma; destruct (H sigma) as [HT Hb].
    assert (Hz := ren_ok_dsubst sigma _ _ _ Hxi); assert (HD1 := wf_ctx_dsubst sigma _ HD).
    rewrite ty_dsubst_ren, tm_dsubst_ren; split.
    + exact (tyof_ren _ _ _ _ _ _ _ Hz HD1 HT).
    + exact (gtm_at_ren n IHm IHt _ _ _ _ _ _ _ _ _ Hz HD1 Hb).
  - intros xi A rho delta Gamma Delta T Hxi HD H.
    apply (proj2 (gty_iff _ _ _ _ _ _)); intros sigma.
    destruct (proj1 (gty_iff _ _ _ _ _ _) H sigma) as [HT Hb].
    assert (Hz := ren_ok_dsubst sigma _ _ _ Hxi); assert (HD1 := wf_ctx_dsubst sigma _ HD).
    rewrite ty_dsubst_ren; split.
    + exact (tyof_ren _ _ _ _ _ _ _ Hz HD1 HT).
    + exact (gtp_at_ren n IHm IHt _ _ _ _ _ _ _ Hz HD1 Hb).
Qed.

Definition gl_ren n : gl_ren_at n := proj1 (gl_ren_all n).
Definition gty_ren n : gty_ren_at n := proj2 (gl_ren_all n).

(** * Examples *)

(** [true] stays glued after weakening. *)
Example gl_true_ren n : gl n TBool (cenv_ren S (fun _ _ _ => RBot)) dvar [TBool] (tm_ren S ttrue)
  (cren S (fun _ _ => RNf ttrue)).
Proof.
  apply (gl_ren n S TBool _ dvar [] [TBool] ttrue); [| | exact (gl_true n)].
  - intros k A H; inversion H.
  - apply wf_ctx_cons_bool; constructor.
Qed.
