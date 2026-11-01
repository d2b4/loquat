(** Readback, eventual definedness and type readback in C4's
    completeness model at path types (C4's Norm, part (n3d7b3c4a),
    docs/plans/c4-norm.md): a path reads back under a fresh dimension
    variable, from readback at its type's line, and is defined where
    its endpoint [0] is; a path type reads back from its line's type
    readback and its endpoints' readback.

    Source: Written here, following C3's NbeGluePath.v (CartesianCircle),
    whose [crb_plam], [crb_path] and [cdef_path] it restates.
    Departures:
    - C3's statements at a type take every closure equal to it; C4's
      are at the premises of a derivation of [teq_] at a path type:
      readback at the line under the fresh dimension, and definedness
      at the endpoint [0].
    - Type readback, which C3 does not state at one type, reads the
      endpoints back at the type's line at [0] and [1], from the
      premise of [teq_path] that relates them.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.NbeReflect, CartesianUniverses.Fuel,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianUniverses Require Import Fuel.
From Loquat.CartesianUniverses Require Export NbeReflect.

(** * Readback and type readback of a path *)

(** A path reads back to [plam u] when its application to the fresh
    dimension variable, under the shift that frees it, reads back to
    [u]. *)
Lemma crb_plam A a0 a1 rho delta c u : cereg rho -> creg c ->
  crb A (cenv_shift dshift rho) (dscons (dvar 0) (dcomp dshift delta))
    (cpapp (comp_shift dshift c) (dvar 0)) u ->
  crb (TPath A a0 a1) rho delta c (plam u).
Proof.
  intros Gr (Mc & _) (k & E). exists (S k); simpl.
  pose proof (cereg_mono _ Gr) as Mr.
  unshelve erewrite (readback_le k k _ _ _ _ _ _ _ _ (le_n k) _ (seq_refl _) _ E); [| | reflexivity].
  - intros j s; apply Mr; lia.
  - intros s; apply vpapp_le; [lia | apply Mc; lia].
Qed.

(** A path type reads back from its line's type readback under the
    fresh dimension variable and its endpoints' readback at the line at
    [0] and [1]. *)
Lemma crbty_path_of A a0 a1 rho delta TA t0 t1 : cereg rho ->
  crbty A (cenv_shift dshift rho) (dscons (dvar 0) (dcomp dshift delta)) TA ->
  crb A rho (dscons d0 delta) (ceval a0 rho delta) t0 ->
  crb A rho (dscons d1 delta) (ceval a1 rho delta) t1 ->
  crbty (TPath A a0 a1) rho delta (TPath TA t0 t1).
Proof.
  intros Gr (kA & EA) (k0 & E0) (k1 & E1).
  set (N := Nat.max kA (Nat.max k0 k1)). exists (S N); simpl.
  assert (LA : kA <= N) by (unfold N; lia). assert (L0 : k0 <= N) by (unfold N; lia).
  assert (L1 : k1 <= N) by (unfold N; lia).
  pose proof (cereg_mono _ Gr) as Mr.
  assert (Hr : forall k, k <= S N -> env_le (cat rho k) (cat rho (S N)))
    by (intros k Hk j s; apply Mr, Hk).
  assert (HA : env_le (cat (cenv_shift dshift rho) kA) (venv dshift (cat rho (S N))))
    by (intros j s; apply Mr; lia).
  assert (V0 : vle (ceval a0 rho delta k0) (eval N a0 (cat rho (S N)) delta))
    by (intros s; apply eval_le; [exact L0 | apply Hr; lia]).
  assert (V1 : vle (ceval a1 rho delta k1) (eval N a1 (cat rho (S N)) delta))
    by (intros s; apply eval_le; [exact L1 | apply Hr; lia]).
  rewrite (readback_ty_le kA N _ _ _ _ _ _ LA HA (seq_refl _) EA).
  rewrite (readback_le k0 N _ _ _ _ _ _ _ _ L0 (Hr k0 ltac:(lia)) (seq_refl _) V0 E0).
  rewrite (readback_le k1 N _ _ _ _ _ _ _ _ L1 (Hr k1 ltac:(lia)) (seq_refl _) V1 E1).
  reflexivity.
Qed.

(** * Readback, definedness and type readback at a path type *)

Lemma crb_path A a0 a1 rho delta A' a0' a1' rho' delta' (RA : stage -> dim -> crel) (RA0 RA1 : crel) R :
  cereg rho -> cereg rho' ->
  releq R (fun c c' => creg c /\ creg c' /\
    (forall sigma r, RA sigma r (cpapp (comp_shift sigma c) r) (cpapp (comp_shift sigma c') r)) /\
    RA0 (cpapp c d0) (ceval a0 rho delta) /\ RA0 (cpapp c' d0) (ceval a0 rho delta) /\
    RA1 (cpapp c d1) (ceval a1 rho delta) /\ RA1 (cpapp c' d1) (ceval a1 rho delta)) ->
  (forall sigma r, crb_at A (cenv_shift sigma rho) (dscons r (dcomp sigma delta))
                     A' (cenv_shift sigma rho') (dscons r (dcomp sigma delta')) (RA sigma r)) ->
  crb_at (TPath A a0 a1) rho delta (TPath A' a0' a1') rho' delta' R.
Proof.
  intros Gr Gr' HR BA c c' Hc; apply HR in Hc as (Rc & Rc' & L & _).
  destruct (BA dshift (dvar 0) _ _ (L dshift (dvar 0))) as (u & Hu & Hu').
  exists (plam u); split; apply crb_plam; assumption.
Qed.

Lemma cdef_path a0 a1 rho delta (RA : stage -> dim -> crel) (RA0 RA1 : crel) R :
  releq R (fun c c' => creg c /\ creg c' /\
    (forall sigma r, RA sigma r (cpapp (comp_shift sigma c) r) (cpapp (comp_shift sigma c') r)) /\
    RA0 (cpapp c d0) (ceval a0 rho delta) /\ RA0 (cpapp c' d0) (ceval a0 rho delta) /\
    RA1 (cpapp c d1) (ceval a1 rho delta) /\ RA1 (cpapp c' d1) (ceval a1 rho delta)) ->
  cdef_at RA0 -> cdef_at R.
Proof.
  intros HR DA c c' Hc sigma; apply HR in Hc as (_ & _ & _ & E0 & _).
  destruct (DA _ _ E0 sigma) as (m & Hm).
  exists m; intros Z; apply Hm; unfold cpapp; rewrite Z; destruct m; reflexivity.
Qed.

Lemma crbty_path A a0 a1 rho delta A' a0' a1' rho' delta' (RA0 RA1 : crel) :
  cereg rho -> cereg rho' ->
  crbty_at A (cenv_shift dshift rho) (dscons (dvar 0) (dcomp dshift delta))
    A' (cenv_shift dshift rho') (dscons (dvar 0) (dcomp dshift delta')) ->
  RA0 (ceval a0 rho delta) (ceval a0' rho' delta') ->
  RA1 (ceval a1 rho delta) (ceval a1' rho' delta') ->
  crb_at A rho (dscons d0 delta) A' rho' (dscons d0 delta') RA0 ->
  crb_at A rho (dscons d1 delta) A' rho' (dscons d1 delta') RA1 ->
  crbty_at (TPath A a0 a1) rho delta (TPath A' a0' a1') rho' delta'.
Proof.
  intros Gr Gr' (TA & HA & HA') E0 E1 B0 B1.
  destruct (B0 _ _ E0) as (t0 & H0 & H0'). destruct (B1 _ _ E1) as (t1 & H1 & H1').
  exists (TPath TA t0 t1); split; apply crbty_path_of; assumption.
Qed.

(** * Examples *)

(** The constant path at [true] reads back, with two units of fuel, as
    the path abstraction of [true]. *)
Example crb_plam_true rho delta :
  crb (TPath TBool ttrue ttrue) rho delta (fun _ _ => RPath (fun _ => RNf ttrue)) (plam ttrue).
Proof. exists 2; reflexivity. Qed.
