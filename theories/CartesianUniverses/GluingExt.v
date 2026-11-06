(** C4's gluing relation (Gluing.v) is extensional in the readings: it
    holds along pointwise equal environments, equal stages and pointwise
    equal computations, and so it is closed under substitutions of
    dimensions. Part (n4b) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here. C3's Gluing.v gets its substitution of
    dimensions from a relation stated at every stage, as here; its
    reading's definedness ([rglued_le]) becomes equality of computations,
    which read at every fuel.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.Gluing, CartesianUniverses.NbeRegular,
    CartesianUniverses.NbeExtReadings, CartesianUniverses.ReadingLaws,
    CartesianUniverses.SyntaxLaws, CartesianUniverses.DimStability,
    CartesianUniverses.NfOf, CartesianUniverses.NbePer,
    CartesianInterval.Decision, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval Require Import Decision.
From Loquat.CartesianUniverses Require Export Gluing.
From Loquat.CartesianUniverses Require Import NbeRegular NbeExtReadings ReadingLaws SyntaxLaws
  DimStability NfOf NbePer.
Import ListNotations.

(** * Readings *)

Lemma rnormal_req a b : req a b -> rnormal a -> rnormal b.
Proof. intros [H1 H2]; destruct a, b; cbn in *; easy. Qed.

Lemma gnf_ext Gamma T u c c' : comp_eq c c' -> gnf Gamma T u c -> gnf Gamma T u c'.
Proof.
  intros E H m; destruct (H m) as [Hn Ht]; split; [exact (rnormal_req _ _ (E m dvar) Hn) |].
  intros t Ht'; apply Ht; rewrite (rnfo_req _ _ (E m dvar)); exact Ht'.
Qed.

Lemma tyof_ext A rho rho' delta delta' Gamma T : ceenv rho rho' -> seq delta delta' ->
  tyof A rho delta Gamma T -> tyof A rho' delta' Gamma T.
Proof.
  intros Er Ed (N & (m & Hm) & H); exists N; split; [exists m | exact H].
  rewrite <- (readback_ty_ext m A (cat rho m) (cat rho' m) delta delta'); [exact Hm | | exact Ed].
  intros k s; apply Er.
Qed.

(** * The clauses *)

Definition gl_ext_at (k : nat) : Prop :=
  forall A rho rho' delta delta' Gamma u c c', ceenv rho rho' -> seq delta delta' -> comp_eq c c' ->
  gl k A rho delta Gamma u c -> gl k A rho' delta' Gamma u c'.

Definition gty_ext_at (k : nat) : Prop :=
  forall A rho rho' delta delta' Gamma T, ceenv rho rho' -> seq delta delta' ->
  gty k A rho delta Gamma T -> gty k A rho' delta' Gamma T.

Section Clauses.
  Variable n : nat.
  Hypothesis IHm : forall k, k < n -> gl_ext_at k.
  Hypothesis IHt : forall k, k < n -> gty_ext_at k.

  Lemma gtm_at_ext A rho rho' delta delta' Gamma T u c c' :
    ceenv rho rho' -> seq delta delta' -> comp_eq c c' ->
    gtm_at n glevel_at A rho delta Gamma T u c -> gtm_at n glevel_at A rho' delta' Gamma T u c'.
  Proof.
    intros Er Ed Ec; destruct A as [| A1 A2 | A1 A2 | A1 a0 a1 | a T1 f B | | l | t]; cbn [gtm_at].
    - apply gnf_ext, Ec.
    - intros H k Hk xi Delta Hxi HD b x Hx Hb.
      refine (IHm k Hk _ _ _ _ _ _ _ _ _ (ceenv_ccons _ _ _ _ (comp_eq_refl x) (ceenv_ren xi _ _ Er)) Ed
                (comp_eq_app _ _ _ _ (comp_eq_ren xi _ _ Ec) (comp_eq_refl x))
                (H k Hk xi Delta Hxi HD b x Hx _)).
      exact (IHm k Hk _ _ _ _ _ _ _ _ _ (ceenv_ren xi _ _ (ceenv_sym _ _ Er)) (seq_sym _ _ Ed)
               (comp_eq_refl x) Hb).
    - intros H k Hk; destruct (H k Hk) as [H1 H2]; split.
      + exact (IHm k Hk _ _ _ _ _ _ _ _ _ Er Ed (comp_eq_fst _ _ Ec) H1).
      + exact (IHm k Hk _ _ _ _ _ _ _ _ _ (ceenv_ccons _ _ _ _ (comp_eq_fst _ _ Ec) Er) Ed
                 (comp_eq_snd _ _ Ec) H2).
    - intros H k Hk r.
      exact (IHm k Hk _ _ _ _ _ _ _ _ _ Er (dscons_seq _ _ _ Ed) (comp_eq_papp _ _ _ Ec) (H k Hk r)).
    - rewrite <- (csubst_ext _ _ a Ed); destruct (decide [] (csubst delta a)).
      + intros H k Hk; exact (IHm k Hk _ _ _ _ _ _ _ _ _ Er Ed Ec (H k Hk)).
      + intros (a' & T' & f' & B' & E & H); exists a', T', f', B'; split; [exact E |].
        intros k Hk; refine (IHm k Hk _ _ _ _ _ _ _ _ _ Er Ed _ (H k Hk)).
        exact (comp_eq_unglue _ _ _ _ _ _ _ _ _ Ed (comp_eq_eval _ _ _ _ _ Er Ed) Ec).
    - intros H m; exact (gs1_le _ _ _ (H m) _ (proj2 (Ec m dvar))).
    - intros (H1 & H2 & H3); split; [| split].
      + intros m t Ht; apply (H1 m t); rewrite <- Ht; apply readback_ext.
        * intros k s; apply Er.
        * exact Ed.
        * intros s; apply Ec.
      + intros A' delta1 Hc k Hk.
        destruct (ccode_ext _ _ _ _ _ (comp_eq_sym _ _ Ec) Hc) as (delta2 & Hd & S).
        exact (IHt k Hk _ _ _ _ _ _ _ (ceenv_code _ _ _ Ec) (seq_sym _ _ S) (H2 _ _ Hd k Hk)).
      + intros e He; exact (H3 e (ccne_ext _ _ _ _ (comp_eq_sym _ _ Ec) He)).
    - assert (Ee : comp_eq (ceval t rho delta) (ceval t rho' delta'))
        by exact (comp_eq_eval _ _ _ _ _ Er Ed).
      intros [H1 H2]; split.
      + intros A' delta1 Hc k Hk.
        destruct (ccode_ext _ _ _ _ _ (comp_eq_sym _ _ Ee) Hc) as (delta2 & Hd & S).
        exact (IHm k Hk _ _ _ _ _ _ _ _ _ (ceenv_code _ _ _ Ee) (seq_sym _ _ S) Ec (H1 _ _ Hd k Hk)).
      + intros e He; exact (gnf_ext _ _ _ _ _ Ec (H2 e (ccne_ext _ _ _ _ (comp_eq_sym _ _ Ee) He))).
  Qed.

  Lemma gtp_at_ext A rho rho' delta delta' Gamma T :
    ceenv rho rho' -> seq delta delta' ->
    gtp_at n glevel_at A rho delta Gamma T -> gtp_at n glevel_at A rho' delta' Gamma T.
  Proof.
    intros Er Ed; destruct A as [| A1 A2 | A1 A2 | A1 a0 a1 | a T1 f B | | l | t]; cbn [gtp_at].
    - exact (fun H => H).
    - intros (T1 & T2 & E & H); exists T1, T2; split; [exact E |].
      intros k Hk xi Delta Hxi HD; destruct (H k Hk xi Delta Hxi HD) as [H1 H2]; split.
      + exact (IHt k Hk _ _ _ _ _ _ _ (ceenv_ren xi _ _ Er) Ed H1).
      + intros b x Hx Hb.
        refine (IHt k Hk _ _ _ _ _ _ _ (ceenv_ccons _ _ _ _ (comp_eq_refl x) (ceenv_ren xi _ _ Er)) Ed
                  (H2 b x Hx _)).
        exact (IHm k Hk _ _ _ _ _ _ _ _ _ (ceenv_ren xi _ _ (ceenv_sym _ _ Er)) (seq_sym _ _ Ed)
                 (comp_eq_refl x) Hb).
    - intros (T1 & T2 & E & H); exists T1, T2; split; [exact E |].
      intros k Hk xi Delta Hxi HD; destruct (H k Hk xi Delta Hxi HD) as [H1 H2]; split.
      + exact (IHt k Hk _ _ _ _ _ _ _ (ceenv_ren xi _ _ Er) Ed H1).
      + intros b x Hx Hb.
        refine (IHt k Hk _ _ _ _ _ _ _ (ceenv_ccons _ _ _ _ (comp_eq_refl x) (ceenv_ren xi _ _ Er)) Ed
                  (H2 b x Hx _)).
        exact (IHm k Hk _ _ _ _ _ _ _ _ _ (ceenv_ren xi _ _ (ceenv_sym _ _ Er)) (seq_sym _ _ Ed)
                 (comp_eq_refl x) Hb).
    - intros (T1 & t0 & t1 & E & H); exists T1, t0, t1; split; [exact E |].
      intros k Hk; destruct (H k Hk) as (HL & H0 & H1); split; [| split].
      + intros r; exact (IHt k Hk _ _ _ _ _ _ _ Er (dscons_seq _ _ _ Ed) (HL r)).
      + exact (IHm k Hk _ _ _ _ _ _ _ _ _ Er (dscons_seq _ _ _ Ed) (comp_eq_eval _ _ _ _ _ Er Ed) H0).
      + exact (IHm k Hk _ _ _ _ _ _ _ _ _ Er (dscons_seq _ _ _ Ed) (comp_eq_eval _ _ _ _ _ Er Ed) H1).
    - rewrite <- (csubst_ext _ _ a Ed); destruct (decide [] (csubst delta a)).
      + intros H k Hk; exact (IHt k Hk _ _ _ _ _ _ _ Er Ed (H k Hk)).
      + intros (a' & T' & f' & B' & E & H); exists a', T', f', B'; split; [exact E |].
        intros k Hk; destruct (H k Hk) as [HB HF]; split.
        * exact (IHt k Hk _ _ _ _ _ _ _ Er Ed HB).
        * intros sigma Hs.
          assert (Ed' : seq (dcomp sigma delta) (dcomp sigma delta'))
            by exact (dcomp_seq _ _ _ _ (seq_refl _) Ed).
          assert (Er' : ceenv (cenv_shift sigma rho) (cenv_shift sigma rho'))
            by exact (ceenv_shift _ _ _ Er).
          destruct (HF sigma ltac:(rewrite (csubst_ext _ _ a Ed'); exact Hs)) as [HT Hf]; split.
          -- exact (IHt k Hk _ _ _ _ _ _ _ Er' Ed' HT).
          -- exact (IHm k Hk _ _ _ _ _ _ _ _ _ Er' Ed' (comp_eq_eval _ _ _ _ _ Er' Ed') Hf).
    - exact (fun H => H).
    - exact (fun H => H).
    - assert (Ee : comp_eq (ceval t rho delta) (ceval t rho' delta'))
        by exact (comp_eq_eval _ _ _ _ _ Er Ed).
      intros H A' delta1 Hc k Hk.
      destruct (ccode_ext _ _ _ _ _ (comp_eq_sym _ _ Ee) Hc) as (delta2 & Hd & S).
      exact (IHt k Hk _ _ _ _ _ _ _ (ceenv_code _ _ _ Ee) (seq_sym _ _ S) (H _ _ Hd k Hk)).
  Qed.
End Clauses.

(** * Extensionality *)

Theorem gl_ext_all n : gl_ext_at n /\ gty_ext_at n.
Proof.
  induction n as [n IH] using (well_founded_induction Wf_nat.lt_wf).
  assert (IHm : forall k, k < n -> gl_ext_at k) by (intros k Hk; exact (proj1 (IH k Hk))).
  assert (IHt : forall k, k < n -> gty_ext_at k) by (intros k Hk; exact (proj2 (IH k Hk))).
  split.
  - intros A rho rho' delta delta' Gamma u c c' Er Ed Ec H.
    apply gl_iff in H; apply gl_iff; destruct H as (T & Hu & H); exists T; split; [exact Hu |].
    intros sigma; destruct (H sigma) as [HT Hb].
    assert (Ed' : seq (dcomp sigma delta) (dcomp sigma delta'))
      by exact (dcomp_seq _ _ _ _ (seq_refl _) Ed).
    split.
    + exact (tyof_ext _ _ _ _ _ _ _ (ceenv_shift _ _ _ Er) Ed' HT).
    + exact (gtm_at_ext n IHm IHt _ _ _ _ _ _ _ _ _ _ (ceenv_shift _ _ _ Er) Ed'
               (comp_eq_shift _ _ _ Ec) Hb).
  - intros A rho rho' delta delta' Gamma T Er Ed H.
    apply (proj2 (gty_iff _ _ _ _ _ _)); intros sigma.
    destruct (proj1 (gty_iff _ _ _ _ _ _) H sigma) as [HT Hb].
    assert (Ed' : seq (dcomp sigma delta) (dcomp sigma delta'))
      by exact (dcomp_seq _ _ _ _ (seq_refl _) Ed).
    split.
    + exact (tyof_ext _ _ _ _ _ _ _ (ceenv_shift _ _ _ Er) Ed' HT).
    + exact (gtp_at_ext n IHm IHt _ _ _ _ _ _ _ (ceenv_shift _ _ _ Er) Ed' Hb).
Qed.

Definition gl_ext n : gl_ext_at n := proj1 (gl_ext_all n).
Definition gty_ext n : gty_ext_at n := proj2 (gl_ext_all n).

(** * Substitution of dimensions *)

Theorem gl_dsubst n tau A rho delta Gamma u c : cereg rho -> creg c ->
  gl n A rho delta Gamma u c ->
  gl n A (cenv_shift tau rho) (dcomp tau delta) (dctx tau Gamma) (tm_dsubst tau u) (comp_shift tau c).
Proof.
  intros Gr Gc H; apply gl_iff in H; apply gl_iff; destruct H as (T & Hu & H).
  exists (ty_dsubst tau T); split; [exact (has_ty_dsubst tau _ _ _ Hu) |].
  intros sigma; destruct (H (dcomp sigma tau)) as [HT Hb].
  rewrite dctx_comp, ty_dsubst_comp, tm_dsubst_comp.
  assert (Er : ceenv (cenv_shift (dcomp sigma tau) rho) (cenv_shift sigma (cenv_shift tau rho)))
    by exact (ceenv_sym _ _ (ceenv_shift_comp _ _ _ Gr)).
  assert (Ed : seq (dcomp (dcomp sigma tau) delta) (dcomp sigma (dcomp tau delta)))
    by exact (dcomp_assoc _ _ _).
  split.
  - exact (tyof_ext _ _ _ _ _ _ _ Er Ed HT).
  - exact (gtm_at_ext n (fun k _ => gl_ext k) (fun k _ => gty_ext k) _ _ _ _ _ _ _ _ _ _ Er Ed
             (comp_eq_sym _ _ (comp_eq_shift_comp _ _ _ Gc)) Hb).
Qed.

Theorem gty_dsubst n tau A rho delta Gamma T : cereg rho ->
  gty n A rho delta Gamma T ->
  gty n A (cenv_shift tau rho) (dcomp tau delta) (dctx tau Gamma) (ty_dsubst tau T).
Proof.
  intros Gr H; apply (proj2 (gty_iff _ _ _ _ _ _)); intros sigma.
  destruct (proj1 (gty_iff _ _ _ _ _ _) H (dcomp sigma tau)) as [HT Hb].
  rewrite dctx_comp, ty_dsubst_comp.
  assert (Er : ceenv (cenv_shift (dcomp sigma tau) rho) (cenv_shift sigma (cenv_shift tau rho)))
    by exact (ceenv_sym _ _ (ceenv_shift_comp _ _ _ Gr)).
  assert (Ed : seq (dcomp (dcomp sigma tau) delta) (dcomp sigma (dcomp tau delta)))
    by exact (dcomp_assoc _ _ _).
  split.
  - exact (tyof_ext _ _ _ _ _ _ _ Er Ed HT).
  - exact (gtp_at_ext n (fun k _ => gl_ext k) (fun k _ => gty_ext k) _ _ _ _ _ _ _ Er Ed Hb).
Qed.

(** * Examples *)

(** [true] stays glued after a substitution of dimensions. *)
Example gl_true_dsubst n tau :
  gl n TBool (cenv_shift tau (fun _ _ _ => RBot)) (dcomp tau dvar) [] ttrue
    (comp_shift tau (fun _ _ => RNf ttrue)).
Proof.
  apply (gl_dsubst n tau TBool _ dvar [] ttrue); [| | exact (gl_true n)].
  - intros k; split; [intros m m' _ s; apply rle_refl | intros m s s' _; reflexivity].
  - split; [intros m m' _ s; apply rle_refl | intros m s s' _; reflexivity].
Qed.
