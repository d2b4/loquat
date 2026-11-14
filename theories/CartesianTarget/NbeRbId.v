(** Readback, eventual definedness and type readback in C5's
    completeness model at identity types. At the identity stage,
    related computations are pairs with cofibrations that hold at the
    same stages and related paths, which read back to the pair of the
    cofibrations' common reading and the path's readback, or the same
    neutral, which reads back to itself; their readings there are
    defined, and an identity type reads back from its underlying type's
    type readback and its ends' readbacks. A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following NbeRbSum.v, its readback at sums,
    after C4's NbeRbSigma.v (CartesianUniverses), whose header gives
    the sources. Departure: C4 has no identity types. Readback at an
    identity type reads the pair at the identity stage, so the path's
    readback is taken at the closures under the identity renaming and
    stage, where the motive gives it; a pair's cofibration reads back
    by [cread], which cofibrations holding at the same stages share.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import Lia.
From Loquat.CartesianTarget Require Import NbeShiftLaws NbeRegularRead NbeRbSum NbeRbS1.
From Loquat.CartesianTarget Require Export NbeReflectId.

(** * Pairs and neutrals at the identity stage *)

(** Cofibrations that hold at the same stages read back alike. *)
Lemma cread_sat_iff a a' :
  (forall sigma, Semantics.sat sigma a <-> Semantics.sat sigma a') -> cread a = cread a'.
Proof.
  intros H; unfold cread; rewrite (ccanon_sat_iff _ _ H), (decide_equiv a a'); [reflexivity | |];
    apply entails_complete; intros sigma Hs; apply H, Hs; now left.
Qed.

(** A pair reads back to the pair of its cofibration's reading and its
    path's readback. *)
Lemma readback_id n A a0 a1 rho delta v : readback (S n) (TId A a0 a1) rho delta v =
  match v dvar with
  | RIdPair c _ =>
      match readback n (TPath (ty_dshift A) a0 a1) rho delta (vidpath v) with
      | Some p => Some (idpair (cread c) p)
      | None => None
      end
  | RNe _ _ _ e => Some e
  | RBot => None
  | _ => Some abort
  end.
Proof. reflexivity. Qed.

Lemma crb_idpair A a0 a1 rho delta c cf t : cenv_mono rho -> creg c -> cidp c cf ->
  crb (TPath (ty_dshift A) a0 a1) rho delta (cidpath c) t ->
  crb (TId A a0 a1) rho delta c (idpair (cread cf) t).
Proof.
  intros Mr Rc (m0 & p0 & H0) (m1 & E1).
  pose proof (proj1 Rc) as Mc.
  assert (Mo : cmono (cidpath c)) by exact (proj1 (creg_idpath _ Rc)).
  set (k := Nat.max m0 m1); exists (S k); rewrite readback_id.
  assert (E2 : readback k (TPath (ty_dshift A) a0 a1) (cat rho (S k)) delta (vidpath (c (S k))) = Some t)
    by exact (readback_le m1 k _ (cat rho m1) (cat rho (S k)) delta delta _ _ _ ltac:(lia)
                ltac:(intros j; apply Mr; lia) (seq_refl _) (Mo m1 (S k) ltac:(lia)) E1).
  pose proof (Mc m0 (S k) ltac:(lia) dvar) as L; rewrite H0 in L.
  destruct (ridpair_head_le rle_order _ _ _ L) as (p1 & E).
  rewrite E; unfold cidpath in E2; rewrite E2; reflexivity.
Qed.

(** A computation that reads a neutral at the identity stage reads back
    to it. *)
Lemma crb_neut_id A a0 a1 rho delta c e : creg c -> cneut c e -> crb (TId A a0 a1) rho delta c e.
Proof.
  intros Rc (m & A1 & rho1 & delta1 & H); exists (S m); simpl.
  pose proof (proj1 Rc m (S m) ltac:(lia) dvar) as L; rewrite H in L.
  destruct (rle_ne_inv _ _ _ _ _ L) as (rho2 & delta2 & -> & _); reflexivity.
Qed.

(** * Readback, definedness and type readback at identity types *)

Section Id.

Variables (RP : (nat -> nat) -> stage -> crel) (R : crel) (P : comp -> comp -> Prop).

Hypothesis HR : releq R (fun c c' => creg c /\ creg c' /\
  (forall xi sigma, id_at (RP xi sigma)
     (cren xi (comp_shift sigma c)) (cren xi (comp_shift sigma c'))) /\ P c c').

Lemma crb_id A a0 a1 rho delta A' a0' a1' rho' delta' : cereg rho -> cereg rho' ->
  crb_at (TPath (ty_dshift A) a0 a1) (cenv_ren (fun n => n) (cenv_shift dvar rho)) (dcomp dvar delta)
    (TPath (ty_dshift A') a0' a1') (cenv_ren (fun n => n) (cenv_shift dvar rho')) (dcomp dvar delta')
    (RP (fun n => n) dvar) ->
  crb_at (TId A a0 a1) rho delta (TId A' a0' a1') rho' delta' R.
Proof.
  intros Gr Gr' BP c c' Hc; apply HR in Hc as (Rc & Rc' & Hs & _).
  pose proof (comp_eq_ren_id_dvar _ Rc) as Ec. pose proof (comp_eq_ren_id_dvar _ Rc') as Ec'.
  destruct (Hs (fun n => n) dvar) as (_ & _ & [(cf & cf' & L & L' & Hf & H) | (e & N & N')]).
  - destruct (BP _ _ H) as (t & Ht & Ht').
    exists (idpair (cread cf) t); split.
    + apply crb_idpair; [exact (cereg_mono _ Gr) | exact Rc | exact (cidp_ext _ _ _ Ec L) |].
      exact (crb_move _ _ _ _ _ _ _ _ (ceenv_ren_id_shift _ Gr) (dcomp_id_l _) (comp_eq_idpath _ _ Ec) Ht).
    + rewrite (cread_sat_iff _ _ Hf).
      apply crb_idpair; [exact (cereg_mono _ Gr') | exact Rc' | exact (cidp_ext _ _ _ Ec' L') |].
      exact (crb_move _ _ _ _ _ _ _ _ (ceenv_ren_id_shift _ Gr') (dcomp_id_l _) (comp_eq_idpath _ _ Ec') Ht').
  - apply cneut_id_cneut in N, N'.
    exists e; split; apply crb_neut_id; first [assumption | eapply cneut_ext; eassumption].
Qed.

Lemma cdef_id : cdef_at R.
Proof.
  intros c c' Hc sigma; apply HR in Hc as (Rc & _ & Hs & _).
  pose proof (fun m => proj2 Rc m sigma (dcomp dvar sigma) (seq_sym _ _ (dcomp_id_l sigma))) as Q.
  destruct (Hs (fun n => n) sigma) as (_ & _ & [(cf & _ & (m & p & L) & _) | (e & (m & A1 & b0 & b1 & rho1 & delta1 & L) & _)]);
    exists m; intros E; specialize (Q m); rewrite E in Q; simpl in Q;
    unfold cren, comp_shift, vren, vshift in L; rewrite Q in L; discriminate L.
Qed.

End Id.

(** An identity type reads back from its underlying type's type
    readback and its ends' readbacks. *)
Lemma crbty_id_of A a0 a1 rho delta TA t0 t1 : cereg rho -> crbty A rho delta TA ->
  crb A rho delta (ceval a0 rho delta) t0 -> crb A rho delta (ceval a1 rho delta) t1 ->
  crbty (TId A a0 a1) rho delta (TId TA t0 t1).
Proof.
  intros Gr (kA & EA) (k0 & E0) (k1 & E1).
  set (N := Nat.max kA (Nat.max k0 k1)). exists (S N); simpl.
  assert (LA : kA <= N) by (unfold N; lia). assert (L0 : k0 <= N) by (unfold N; lia).
  assert (L1 : k1 <= N) by (unfold N; lia).
  pose proof (cereg_mono _ Gr) as Mr.
  assert (Hr : forall k, k <= S N -> env_le (cat rho k) (cat rho (S N)))
    by (intros k Hk j s; apply Mr, Hk).
  assert (V0 : vle (ceval a0 rho delta k0) (eval N a0 (cat rho (S N)) delta))
    by (intros s; apply eval_le; [exact L0 | apply Hr; lia]).
  assert (V1 : vle (ceval a1 rho delta k1) (eval N a1 (cat rho (S N)) delta))
    by (intros s; apply eval_le; [exact L1 | apply Hr; lia]).
  rewrite (readback_ty_le kA N _ _ _ _ _ _ LA (Hr kA ltac:(lia)) (seq_refl _) EA).
  rewrite (readback_le k0 N _ _ _ _ _ _ _ _ L0 (Hr k0 ltac:(lia)) (seq_refl _) V0 E0).
  rewrite (readback_le k1 N _ _ _ _ _ _ _ _ L1 (Hr k1 ltac:(lia)) (seq_refl _) V1 E1).
  reflexivity.
Qed.

Lemma crbty_id A a0 a1 rho delta A' a0' a1' rho' delta' (RA : crel) : cereg rho -> cereg rho' ->
  crbty_at A (cenv_ren (fun n => n) (cenv_shift dvar rho)) (dcomp dvar delta)
    A' (cenv_ren (fun n => n) (cenv_shift dvar rho')) (dcomp dvar delta') ->
  RA (ceval a0 (cenv_ren (fun n => n) (cenv_shift dvar rho)) (dcomp dvar delta))
    (ceval a0' (cenv_ren (fun n => n) (cenv_shift dvar rho')) (dcomp dvar delta')) ->
  RA (ceval a1 (cenv_ren (fun n => n) (cenv_shift dvar rho)) (dcomp dvar delta))
    (ceval a1' (cenv_ren (fun n => n) (cenv_shift dvar rho')) (dcomp dvar delta')) ->
  crb_at A (cenv_ren (fun n => n) (cenv_shift dvar rho)) (dcomp dvar delta)
    A' (cenv_ren (fun n => n) (cenv_shift dvar rho')) (dcomp dvar delta') RA ->
  crbty_at (TId A a0 a1) rho delta (TId A' a0' a1') rho' delta'.
Proof.
  intros Gr Gr' (TA & HA & HA') E0 E1 B.
  destruct (B _ _ E0) as (t0 & H0 & H0'). destruct (B _ _ E1) as (t1 & H1 & H1').
  pose proof (ceenv_ren_id_shift _ Gr) as E. pose proof (ceenv_ren_id_shift _ Gr') as E'.
  exists (TId TA t0 t1); split.
  - exact (crbty_ext _ _ _ _ _ _ E (dcomp_id_l _)
             (crbty_id_of _ _ _ _ _ _ _ _ (cereg_ren _ _ (cereg_shift _ _ Gr)) HA H0 H1)).
  - exact (crbty_ext _ _ _ _ _ _ E' (dcomp_id_l _)
             (crbty_id_of _ _ _ _ _ _ _ _ (cereg_ren _ _ (cereg_shift _ _ Gr')) HA' H0' H1')).
Qed.

(** * Examples *)

(** With one unit of fuel, a pair does not read back: reading back its
    path takes another. *)
Example readback_id_one A a0 a1 rho delta cf p :
  readback 1 (TId A a0 a1) rho delta (fun _ => RIdPair cf p) = None.
Proof. reflexivity. Qed.
