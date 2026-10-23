(** C4-SNe's computability predicates at path types, for readings: a
    path type is computable when its line, at the syntactic line, and
    its endpoints are; a term of a path type, when its application to
    the fresh dimension is; and a path application, given the path
    type's syntactic line.

    Source: Written here, for the soundness of the normalization
    function of Evaluation.v, part (u4d1b1) of the experiment
    "Injectivity under a cubical universe" (docs/system-map.md,
    "Experiments"), following the path cases of CartesianPaths_SNe's
    [fundamental] (C1b-SNe, Normalization.v). Departure: the
    predicates are stated at the normal type, so path application,
    whose type's syntactic line is not its normal line, asks for the
    syntactic line's computability as a hypothesis, where C1b-SNe
    inverts the type's equality.

    System: CartesianUniverses_SNe. Layer: semantic metatheory.
    Dependencies: CartesianUniverses_SNe.Reflection,
    CartesianUniverses_SNe.NormLaws, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianUniverses_SNe Require Export Reflection NormLaws.
Import ListNotations.

(** * Readings at a later stage *)

Lemma tren_shift T rho : tren dvar T T -> tren dvar (tshift rho T) (tshift rho T).
Proof.
  intros H s s' c Hc Hs; unfold tshift; apply H; [exact Hc |].
  intros n; unfold dcomp at 1 2; cbn [dsubst].
  unfold dcomp; rewrite <- (seq_ren s s' dvar c (rho n) Hs), dsubst_id; reflexivity.
Qed.

Lemma vren_shift v rho : vren dvar v v -> vren dvar (vshift rho v) (vshift rho v).
Proof.
  intros H s s' c Hc Hs; unfold vshift; apply H; [exact Hc |].
  intros n; unfold dcomp at 1 2; cbn [dsubst].
  unfold dcomp; rewrite <- (seq_ren s s' dvar c (rho n) Hs), dsubst_id; reflexivity.
Qed.

Lemma dctx_dup rho Delta : dctx (dup rho) (dshift_ctx Delta) = dshift_ctx (dctx rho Delta).
Proof.
  change (dshift_ctx Delta) with (dctx dshift Delta).
  change (dshift_ctx (dctx rho Delta)) with (dctx dshift (dctx rho Delta)).
  rewrite !dctx_comp; apply map_ext; intros A; apply ty_dsubst_ext; intros n; reflexivity.
Qed.

Lemma tline_dup T rho : trel T T -> tsim (tshift (dup rho) (tline T)) (tline (tshift rho T)).
Proof.
  intros H s; unfold tshift, tline; apply rline_rteq, H.
  intros n; unfold dcomp; cbn; rewrite dsubst_comp; reflexivity.
Qed.

Lemma vline_dup v rho : vrel v v -> vsim (vshift (dup rho) (vline v)) (vline (vshift rho v)).
Proof.
  intros H s; unfold vshift, vline; apply rapp_req, H.
  intros n; unfold dcomp; cbn; rewrite dsubst_comp; reflexivity.
Qed.

Lemma trel_tend r T : trel T T -> trel (tend r T) (tend r T).
Proof. intros H s s' Hs; apply rline_rteq, H, Hs. Qed.

Lemma vrel_vend0 T : trel T T -> vrel (vend0 T) (vend0 T).
Proof. intros H s s' Hs; apply rend0_rteq, H, Hs. Qed.

Lemma vrel_vend1 T : trel T T -> vrel (vend1 T) (vend1 T).
Proof. intros H s s' Hs; apply rend1_rteq, H, Hs. Qed.

(** * Reification at every level *)

Lemma reify_all T v Gamma A u k :
  tren dvar T T -> vren dvar v v -> (forall n, compty n T Gamma A) ->
  (forall n, comp n T v Gamma A u) -> fuel T v <= k -> tm_eq Gamma u (readback k T v) A.
Proof.
  intros HT Hv HA H Hk; rewrite (readback_fuel k T v HT Hv Hk).
  apply (reify (fuel T v)); auto.
Qed.

Lemma reify_ty_all T Gamma A k :
  tren dvar T T -> compty 1 T Gamma A -> tfuel T <= k -> ty_eq Gamma A (readback_ty k T).
Proof. intros HT HA Hk; rewrite (readback_ty_fuel k T HT Hk); exact (reify_ty 0 _ _ _ HA). Qed.

(** * Path types *)

(** The normal type of a path type, in terms of its parts. *)
Lemma nty_path_eq T :
  rhd (T dvar) = 2 ->
  nty T = TPath (readback_ty (rdepth (T dvar)) (tline T))
            (readback (rdepth (T dvar)) (tend d0 T) (vend0 T))
            (readback (rdepth (T dvar)) (tend d1 T) (vend1 T)).
Proof. unfold nty, tfuel; cbn [readback_ty]; destruct (T dvar); try discriminate; reflexivity. Qed.

(** The syntactic line at a later stage. *)
Lemma line_at T Delta A rho n :
  trel T T -> (forall n, compty n (tline T) (dshift_ctx Delta) A) ->
  compty n (tline (tshift rho T)) (dshift_ctx (dctx rho Delta)) (ty_dsubst (dup rho) A).
Proof.
  intros HT HL; rewrite <- dctx_dup.
  apply compty_ext with (tshift (dup rho) (tline T)); [apply tline_dup, HT |].
  apply compty_dsubst; [apply trel_tline, HT | apply HL].
Qed.

(** The syntactic line equals the normal line. *)
Lemma line_eq T Delta A rho :
  trel T T -> tren dvar T T -> rhd (tshift rho T dvar) = 2 ->
  (forall n, compty n (tline T) (dshift_ctx Delta) A) ->
  ty_eq (dshift_ctx (dctx rho Delta)) (ty_dsubst (dup rho) A)
    (readback_ty (rdepth (tshift rho T dvar)) (tline (tshift rho T))).
Proof.
  intros HT HTr Hp HL; apply reify_ty_all;
    [apply tline_ren, tren_shift, HTr | apply line_at; assumption |].
  unfold tfuel; rewrite rdepth_tline by (apply tren_shift, HTr).
  destruct (tshift rho T dvar); try discriminate Hp; cbn [rline rdepth]; lia.
Qed.

(** The type at an endpoint, from the line. *)
Lemma compty_end r T Delta A :
  trel T T -> r = d0 \/ r = d1 -> (forall n, compty n (tline T) (dshift_ctx Delta) A) ->
  forall n, compty n (tend r T) Delta (ty_dsubst1 r A).
Proof.
  intros HT Hr HL n.
  pose proof (compty_dsubst n (dscons r dvar) _ _ _ (trel_tline _ HT) (HL n)) as H.
  rewrite dctx_dscons_dshift, dctx_id in H.
  exact (compty_ext _ _ _ _ _ (tinst_end r T HT Hr) H).
Qed.

(** An endpoint at a later stage, equal to the normal endpoint. *)
Lemma end_at r T w Delta A a rho k :
  trel T T -> tren dvar T T -> vrel w w -> vren dvar w w -> r = d0 \/ r = d1 ->
  (forall n, compty n (tline T) (dshift_ctx Delta) A) ->
  (forall n, comp n (tend r T) w Delta (ty_dsubst1 r A) a) ->
  fuel (tend r (tshift rho T)) (vshift rho w) <= k ->
  (forall n, compty n (tend r (tshift rho T)) (dctx rho Delta)
               (ty_dsubst1 r (ty_dsubst (dup rho) A))) /\
  (forall n, comp n (tend r (tshift rho T)) (vshift rho w) (dctx rho Delta)
               (ty_dsubst1 r (ty_dsubst (dup rho) A)) (tm_dsubst rho a)) /\
  tm_eq (dctx rho Delta) (tm_dsubst rho a) (readback k (tend r (tshift rho T)) (vshift rho w))
    (ty_dsubst1 r (ty_dsubst (dup rho) A)).
Proof.
  intros HT HTr Hw Hwr Hr HL Ha Hk.
  assert (Er : ty_dsubst rho (ty_dsubst1 r A) = ty_dsubst1 r (ty_dsubst (dup rho) A))
    by (rewrite ty_dsubst_dsubst1; destruct Hr as [-> | ->]; reflexivity).
  assert (HA : forall n, compty n (tend r (tshift rho T)) (dctx rho Delta)
                 (ty_dsubst1 r (ty_dsubst (dup rho) A))).
  { intros n; rewrite <- Er; change (tend r (tshift rho T)) with (tshift rho (tend r T));
    apply compty_dsubst;
      [apply trel_tend, HT | apply compty_end; assumption]. }
  assert (Hc : forall n, comp n (tend r (tshift rho T)) (vshift rho w) (dctx rho Delta)
                 (ty_dsubst1 r (ty_dsubst (dup rho) A)) (tm_dsubst rho a)).
  { intros n; rewrite <- Er; change (tend r (tshift rho T)) with (tshift rho (tend r T));
    apply comp_dsubst; [apply trel_tend, HT | exact Hw | apply Ha]. }
  split; [exact HA | split; [exact Hc |]].
  apply reify_all; [apply tend_ren, tren_shift, HTr; exact Hr | apply vren_shift, Hwr
    | exact HA | exact Hc | exact Hk].
Qed.

(** A path type is computable when its line is, at the syntactic line,
    and its endpoints are, at the line's instances. *)
Theorem compty_path T Delta A a0 a1 :
  trel T T -> tren dvar T T -> (forall s, rhd (T s) = 2) ->
  (forall n, compty n (tline T) (dshift_ctx Delta) A) ->
  (forall n, comp n (tend d0 T) (vend0 T) Delta (ty_dsubst1 d0 A) a0) ->
  (forall n, comp n (tend d1 T) (vend1 T) Delta (ty_dsubst1 d1 A) a1) ->
  forall n, compty n T Delta (TPath A a0 a1).
Proof.
  intros HT HTr Hp HL H0 H1 [| m]; [exact I |]; intros rho.
  assert (Hp' : rhd (tshift rho T dvar) = 2) by apply Hp.
  pose proof (line_eq _ _ _ rho HT HTr Hp' HL) as EL.
  set (k := rdepth (tshift rho T dvar)) in EL.
  assert (Hk0 : fuel (tend d0 (tshift rho T)) (vshift rho (vend0 T)) <= k).
  { generalize Hp'; unfold k, fuel, tend, vend0, vshift, tshift.
    destruct (T (dcomp dvar rho)); cbn [rline rend0 rdepth rhd]; intros E; try discriminate E;
      lia. }
  assert (Hk1 : fuel (tend d1 (tshift rho T)) (vshift rho (vend1 T)) <= k).
  { generalize Hp'; unfold k, fuel, tend, vend1, vshift, tshift.
    destruct (T (dcomp dvar rho)); cbn [rline rend1 rdepth rhd]; intros E; try discriminate E;
      lia. }
  destruct (end_at d0 T (vend0 T) _ _ _ rho k HT HTr (vrel_vend0 _ HT) (vend0_ren _ HTr)
    (or_introl eq_refl) HL H0 Hk0) as (HA0 & Hc0 & E0).
  destruct (end_at d1 T (vend1 T) _ _ _ rho k HT HTr (vrel_vend1 _ HT) (vend1_ren _ HTr)
    (or_intror eq_refl) HL H1 Hk1) as (HA1 & Hc1 & E1).
  unfold compty1; rewrite (nty_path_eq _ Hp'); fold k; cbn [ty_dsubst].
  split; [apply TE_path; assumption |].
  split; [intros s; right; unfold tshift; rewrite !Hp; reflexivity |].
  split; [| split].
  - exact (compty_conv _ _ _ _ _ (line_at _ _ _ rho m HT HL) EL).
  - apply comp_tm_eq with (tm_dsubst rho a0).
    + exact (compty_conv _ _ _ _ _ (HA0 m) (ty_eq_line d0 _ _ _ EL)).
    + exact (comp_conv _ _ _ _ _ _ _ (Hc0 m) (ty_eq_line d0 _ _ _ EL)).
    + exact (E_conv _ _ _ _ _ E0 (ty_eq_line d0 _ _ _ EL)).
    + exact (T_conv _ _ _ _ (proj2 (tm_eq_typed _ _ _ _ E0)) (ty_eq_line d0 _ _ _ EL)).
  - apply comp_tm_eq with (tm_dsubst rho a1).
    + exact (compty_conv _ _ _ _ _ (HA1 m) (ty_eq_line d1 _ _ _ EL)).
    + exact (comp_conv _ _ _ _ _ _ _ (Hc1 m) (ty_eq_line d1 _ _ _ EL)).
    + exact (E_conv _ _ _ _ _ E1 (ty_eq_line d1 _ _ _ EL)).
    + exact (T_conv _ _ _ _ (proj2 (tm_eq_typed _ _ _ _ E1)) (ty_eq_line d1 _ _ _ EL)).
Qed.

(** The syntactic line equals the normal line, at the identity. *)
Lemma line_eq0 T Delta A :
  tren dvar T T -> rhd (T dvar) = 2 ->
  (forall n, compty n (tline T) (dshift_ctx Delta) A) ->
  ty_eq (dshift_ctx Delta) A (readback_ty (rdepth (T dvar)) (tline T)).
Proof.
  intros HTr Hp HL; apply reify_ty_all; [apply tline_ren, HTr | apply HL |].
  unfold tfuel; rewrite rdepth_tline by exact HTr.
  destruct (T dvar); try discriminate Hp; cbn [rline rdepth]; lia.
Qed.

(** A term of a path type is computable when its application to the
    fresh dimension is, at the syntactic line. *)
Theorem comp_path_intro T v Delta A a0 a1 u :
  trel T T -> tren dvar T T -> vrel v v -> (forall s, rhd (T s) = 2) ->
  (forall n, compty n (tline T) (dshift_ctx Delta) A) ->
  has_ty Delta u (TPath A a0 a1) ->
  (forall n, comp n (tline T) (vline v) (dshift_ctx Delta) A (papp (tm_dshift u) (dvar 0))) ->
  forall n, comp n T v Delta (TPath A a0 a1) u.
Proof.
  intros HT HTr Hv Hp HL Hu H [| m]; [exact I |]; intros rho.
  assert (Hp' : rhd (tshift rho T dvar) = 2) by apply Hp.
  pose proof (line_eq _ _ _ rho HT HTr Hp' HL) as EL.
  split; [exact (has_ty_dsubst rho _ _ _ Hu) |].
  rewrite (nty_path_eq _ Hp').
  apply comp_conv with (ty_dsubst (dup rho) A); [| exact EL].
  rewrite <- dctx_dup.
  eapply comp_ext; [apply tline_dup, HT | apply vline_dup, Hv |].
  replace (papp (tm_dshift (tm_dsubst rho u)) (dvar 0))
    with (tm_dsubst (dup rho) (papp (tm_dshift u) (dvar 0)))
    by (cbn [tm_dsubst]; rewrite tm_dsubst_up_shift; reflexivity).
  apply comp_dsubst; [apply trel_tline, HT | apply vrel_vline, Hv | apply H].
Qed.

(** Path application, given the syntactic line of the path type. *)
Theorem comp_path_app T v Delta A a0 a1 u r :
  trel T T -> tren dvar T T -> vrel v v -> rhd (T dvar) = 2 ->
  (forall n, compty n (tline T) (dshift_ctx Delta) A) ->
  (forall n, comp n T v Delta (TPath A a0 a1) u) ->
  forall n, comp n (tinst r T) (vinst r v) Delta (ty_dsubst1 r A) (papp u r).
Proof.
  intros HT HTr Hv Hp HL H n.
  destruct (comp_id _ _ _ _ _ _ (H (S n))) as [_ Hm].
  rewrite (nty_path_eq _ Hp) in Hm.
  pose proof (comp_dsubst n (dscons r dvar) _ _ _ _ _ (trel_tline _ HT) (vrel_vline _ Hv) Hm)
    as Hr.
  rewrite dctx_dscons_dshift, dctx_id in Hr.
  replace (tm_dsubst (dscons r dvar) (papp (tm_dshift u) (dvar 0))) with (papp u r) in Hr
    by (cbn [tm_dsubst dsubst dscons]; fold (tm_dsubst1 r (tm_dshift u));
        now rewrite tm_dsubst1_shift).
  apply comp_conv with (ty_dsubst1 r (readback_ty (rdepth (T dvar)) (tline T))); [exact Hr |].
  apply ty_eq_line, TE_sym, line_eq0; assumption.
Qed.
