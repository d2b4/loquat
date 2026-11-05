(** The neutral [unglue] in C4's completeness model (C4's Norm, part
    (n3d7b3d2b2), docs/plans/c4-norm.md): off the cofibration of a Glue
    type, [unglue] of a computation that reads a neutral at a Glue
    closure reads, up to the fuel, the neutral [unglue] reflected at
    the base of a closure equal to the Glue type's; where the
    cofibration holds, [unglue] is, up to the fuel, the equivalence's
    function. A derivation from a Glue type off its cofibration to a
    closure at its head is a [teq_glue].

    Source: Written here, following C3's NbeNeUnglue.v
    (CartesianCircle), whose [rcof_unglue], [rcof_cunglue_off],
    [cneu_unglue] and [ccof_unglue_on] it restates. Departures:
    - C4's [unglue] off the cofibration reads by fuel ([vunglue]), so
      the neutral [unglue] agrees with its reflection at the base up to
      the fuel ([rcof_vunglue], [rcof_unglue_reflect]).
    - A neutral reading at a Glue type is moved to a closure at its
      head by NbeReflect.v's [cneu_head], where a derivation from a
      Glue type off its cofibration is a [teq_glue]
      ([teq_glue_off_inv]); C3 inverts its [cteq] instead.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeRbGlue, CartesianUniverses.Fuel,
    CartesianUniverses.NbeShiftCodes, CartesianInterval.FacesCanon,
    CartesianInterval.Decision, CartesianInterval.InstanceLaws,
    CartesianInterval.StageDecisions, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia.
From Loquat.CartesianInterval Require Import FacesCanon Decision InstanceLaws StageDecisions.
From Loquat.CartesianUniverses Require Import Fuel NbeShiftCodes.
From Loquat.CartesianUniverses Require Export NbeRbGlue.
Import ListNotations.

(** * The neutral [unglue] *)

(** [unglue] off the cofibration preserves cofinality of monotone
    families of readings. *)
Lemma rcof_vunglue f g : (forall m m', m <= m' -> rle (f m) (f m')) ->
  (forall m m', m <= m' -> rle (g m) (g m')) ->
  rcof f g -> rcof (fun m => vunglue m (f m)) (fun m => vunglue m (g m)).
Proof.
  intros Mf Mg (H1 & H2); split; intros m;
    [destruct (H1 m) as (m' & H) | destruct (H2 m) as (m' & H)];
    exists (Nat.max m m'); apply vunglue_le; try lia;
    [exact (rle_trans _ _ _ H (Mg _ _ (Nat.le_max_r _ _)))
    | exact (rle_trans _ _ _ H (Mf _ _ (Nat.le_max_r _ _)))].
Qed.

(** Off the cofibration at the stage, [unglue] reads, up to the fuel,
    [vunglue] of the computation. *)
Lemma rcof_cunglue_off a rho delta wf c sigma : cmono c ->
  decide [] (csubst (dcomp sigma delta) a) = false ->
  rcof (fun m => cunglue a rho delta wf c m sigma) (fun m => vunglue m (c m sigma)).
Proof.
  intros Mc E; split; intros [| m].
  - exists 0; exact I.
  - exists (S m); unfold cunglue; cbn [vunglue_at]; rewrite E; apply vunglue_le; [lia | apply rle_refl].
  - exists 0; destruct (c 0 sigma); exact I.
  - exists (S (S m)); unfold cunglue; cbn [vunglue_at]; rewrite E; apply vunglue_le; [lia | apply Mc; lia].
Qed.

(** [unglue] of a neutral reflected at a Glue type off its cofibration
    is, up to the fuel, the neutral [unglue] reflected at the base. *)
Lemma rcof_unglue_reflect a T f B rho delta e : cenv_mono rho -> decide [] (csubst delta a) = false ->
  rcof (fun m => vunglue m (reflect m (TGlue a T f B) (cat rho m) delta e))
    (fun m => reflect m B (cat rho m) delta (unglue (ccanon (csubst delta a)) abort e)).
Proof.
  intros M E.
  assert (Hr : forall n, vunglue (S n) (reflect (S n) (TGlue a T f B) (cat rho (S n)) delta e)
                         = reflect n B (cat rho (S n)) delta (unglue (ccanon (csubst delta a)) abort e))
    by (intros n; simpl; rewrite E; reflexivity).
  split; intros [| m].
  - exists 0; exact I.
  - exists (S m); rewrite Hr; apply reflect_le; [lia | intros k; apply M; lia | apply seq_refl].
  - exists 0; exact I.
  - exists (S (S m)); rewrite Hr; apply reflect_le; [lia | intros k; apply M; lia | apply seq_refl].
Qed.

(** [unglue] where the cofibration holds is, up to the fuel, the
    equivalence's function. *)
Lemma ccof_unglue_on a rho delta wf c : decide [] (csubst delta a) = true -> creg wf -> creg c ->
  ccof (cunglue a rho delta wf c) (capp (cfst wf) c).
Proof.
  intros E Rw Rc; split; intros [| m].
  - exists 0; intros s; exact I.
  - exists (S m); intros s; unfold cunglue, capp, cfst; cbn [vunglue_at].
    rewrite (decide_dcomp _ _ _ E); apply vapp_le;
      [lia | apply vfst_le; [lia | apply rle_refl] | apply vle_refl].
  - exists 1; intros s; unfold cunglue, capp, cfst; cbn [vunglue_at].
    rewrite (decide_dcomp _ _ _ E); exact I.
  - exists (S (S m)); intros s; unfold cunglue, capp, cfst; cbn [vunglue_at].
    rewrite (decide_dcomp _ _ _ E); apply vapp_le;
      [lia | apply vfst_le; [lia | apply (proj1 Rw); lia] | apply vle_shift, (proj1 Rc); lia].
Qed.

Section Unglue.

Variables (l : nat) (U : nat -> crel).

(** * Derivations from a Glue type *)

(** A derivation from a Glue type off its cofibration to a closure at
    its head is a [teq_glue]: the closure is a Glue type whose
    cofibration holds at the same later stages, and the derivation's
    relation relates the [unglue]s at the base. *)
Lemma teq_glue_off_inv a T f B rho delta A2 rho2 delta2 R :
  decide [] (csubst delta a) = false -> lhead A2 rho2 delta2 ->
  teq_ l U (TGlue a T f B) rho delta A2 rho2 delta2 R ->
  exists a2 T2 f2 B2 RB0, A2 = TGlue a2 T2 f2 B2 /\
    (forall sigma, decide [] (csubst (dcomp sigma delta) a)
                   = decide [] (csubst (dcomp sigma delta2) a2)) /\
    teq_ l U B rho delta B2 rho2 delta2 RB0 /\
    forall c c', R c c' ->
      RB0 (cunglue a rho delta (ceval f rho delta) c) (cunglue a rho delta (ceval f rho delta) c').
Proof.
  intros E Hl D; inversion D; subst.
  - exists a', T', f', B', RB0; split; [reflexivity | split; [exact H5 | split; [exact H6 |]]].
    intros c c' Hc; apply H21 in Hc; tauto.
  - congruence.
  - unfold lhead in Hl; congruence.
  - destruct (proj1 H0) as (A3 & delta3 & Hc); destruct (Hl _ _ Hc).
Qed.

(** [unglue] of a neutral read at a Glue closure off its cofibration is
    the neutral [unglue] read at its base. *)
Lemma cneu_unglue a T f B rho delta c sigma e u sigma' : cmono c ->
  decide [] (csubst delta a) = false ->
  cneu l U (TGlue a T f B) rho delta c sigma e ->
  rcof (fun m => u m sigma') (fun m => vunglue m (c m sigma)) ->
  cneu l U B rho delta u sigma' (unglue (ccanon (csubst delta a)) abort e).
Proof.
  intros Mc E N Hu.
  destruct (cneu_head l U _ _ _ _ _ _ (E : lhead (TGlue a T f B) rho delta) N)
    as (A1 & rho1 & delta1 & R1 & G1 & Hh & D & C).
  destruct (teq_glue_off_inv _ _ _ _ _ _ _ _ _ _ E Hh D)
    as (a1 & T1 & f1 & B1 & RB0 & -> & Ed & DB & _).
  exists B1, rho1, delta1, RB0; split; [exact G1 | split; [exact DB |]].
  rewrite (ccanon_agree _ _ _ _ Ed).
  refine (rcof_trans _ _ _ Hu (rcof_trans _ _ _ (rcof_vunglue _ _ _ _ C) _)).
  - intros m m' Hm; apply Mc, Hm.
  - intros m m' Hm; apply reflect_le;
      [exact Hm | intros k; apply (cereg_mono _ G1); exact Hm | apply seq_refl].
  - exact (rcof_unglue_reflect _ _ _ _ _ _ _ (cereg_mono _ G1) Hh).
Qed.

End Unglue.
