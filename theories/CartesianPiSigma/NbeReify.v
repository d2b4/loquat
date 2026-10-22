(** Reflection, gluing, readback and eventual definedness in C1c's
    completeness model at every type, by induction on the type from
    their cases at [bool], [Σ], [Π] and path types (NbeGlueBool.v,
    NbeGlueSigma.v, NbeGluePi.v, NbeGluePath.v); and type readback:
    equal type closures read back to one normal type.

    Source: Written here, following Abel, Normalization by Evaluation:
    Dependent Types and Impredicativity, habilitation thesis, LMU
    München, §4.5 (pp. 47–48), whose earlier proofs show reflection and
    reification by induction on the type, and whose types read back as
    values of a universe. Departure: C1c has no universe, so a type
    closure reads back by its own readback, and equal type closures
    read back alike by induction on the type, reading a family at the
    variable reflected at its domain and a path type's endpoints by
    readback at its component.

    System: CartesianPiSigma. Layer: algorithms.
    Dependencies: CartesianPiSigma.NbeGlueBool, CartesianPiSigma.NbeGluePath,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith Lia.
From Loquat.CartesianPiSigma Require Export NbeGlueBool NbeGluePath.

(** * At every type *)

Theorem creify A : crefl_at A /\ cglue_at A /\ crb_at A /\ cdef_at A.
Proof.
  induction A as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1];
    try destruct IHA as (RA & GA & BA & DA); try destruct IHB as (RB & GB & BB & DB).
  - exact (conj crefl_bool (conj cglue_bool (conj crb_bool cdef_bool))).
  - split; [| split; [| split]];
      first [apply crefl_pi | apply cglue_pi | apply crb_pi | apply cdef_pi]; assumption.
  - split; [| split; [| split]];
      first [apply crefl_sigma | apply cglue_sigma | apply crb_sigma | apply cdef_sigma];
      assumption.
  - split; [| split; [| split]];
      first [apply crefl_path | apply cglue_path | apply crb_path | apply cdef_path];
      assumption.
Qed.

Corollary crefl A : crefl_at A.
Proof. apply creify. Qed.

Corollary cglue A : cglue_at A.
Proof. apply creify. Qed.

Corollary crb_rel A : crb_at A.
Proof. apply creify. Qed.

Corollary cdef A : cdef_at A.
Proof. apply creify. Qed.

(** * Type readback *)

(** The type closure [(A, ρ, δ)] reads back to [T], at some fuel. *)
Definition crbty (A : ty) (rho : cenv) (delta : stage) (T : ty) : Prop :=
  exists m, readback_ty m A (cat rho m) delta = Some T.

Lemma readback_ty_le n m A rho rho' delta delta' X :
  n <= m -> env_le rho rho' -> seq delta delta' ->
  readback_ty n A rho delta = Some X -> readback_ty m A rho' delta' = Some X.
Proof. intros Hl; apply (proj2 (proj2 (proj2 (proj2 (proj2 (fuel_mono n m Hl)))))). Qed.

Lemma cat_le rho k m : cereg rho -> k <= m -> env_le (cat rho k) (cat rho m).
Proof. intros Gr Hl j; apply (cenv_mono_reg _ Gr j _ _ Hl). Qed.

(** A family reads back at the variable reflected at its domain. *)
Lemma crbty_bind A B rho delta TA TB : cereg rho ->
  crbty A rho delta TA ->
  crbty B (ccons (cvar A (cenv_ren S (cenv_shift dvar rho)) (dcomp dvar delta))
             (cenv_ren S (cenv_shift dvar rho))) (dcomp dvar delta) TB ->
  exists n, readback_ty n A (cat rho (S n)) delta = Some TA /\
    readback_ty n B (econs (vreflect A (renv S (cat rho (S n))) delta (var 0))
                       (renv S (cat rho (S n)))) delta = Some TB.
Proof.
  intros Gr (k & E) (k' & E'). exists (Nat.max k k'); split.
  - revert E; apply readback_ty_le; [lia | apply cat_le; [exact Gr | lia] | apply seq_refl].
  - revert E'; apply readback_ty_le; [lia | | apply dcomp_id_l].
    assert (Hr : env_le (cat (cenv_ren S (cenv_shift dvar rho)) k')
                   (renv S (cat rho (S (Nat.max k k')))))
      by (intros j s; apply rle_ren, (vle_shift_id (rho j) k' _ (Gr j)); lia).
    intros [| j]; [| apply Hr].
    apply vle_reflect; [exact Hr | apply dcomp_id_l].
Qed.

Lemma crbty_pi A B rho delta TA TB : cereg rho ->
  crbty A rho delta TA ->
  crbty B (ccons (cvar A (cenv_ren S (cenv_shift dvar rho)) (dcomp dvar delta))
             (cenv_ren S (cenv_shift dvar rho))) (dcomp dvar delta) TB ->
  crbty (TPi A B) rho delta (TPi TA TB).
Proof.
  intros Gr HA HB; destruct (crbty_bind _ _ _ _ _ _ Gr HA HB) as (n & E & E').
  exists (S n); cbn [readback_ty]; rewrite E, E'; reflexivity.
Qed.

Lemma crbty_sigma A B rho delta TA TB : cereg rho ->
  crbty A rho delta TA ->
  crbty B (ccons (cvar A (cenv_ren S (cenv_shift dvar rho)) (dcomp dvar delta))
             (cenv_ren S (cenv_shift dvar rho))) (dcomp dvar delta) TB ->
  crbty (TSigma A B) rho delta (TSigma TA TB).
Proof.
  intros Gr HA HB; destruct (crbty_bind _ _ _ _ _ _ Gr HA HB) as (n & E & E').
  exists (S n); cbn [readback_ty]; rewrite E, E'; reflexivity.
Qed.

(** A path type reads back its component under a fresh dimension
    variable, and its endpoints at the component. *)
Lemma crbty_path A a0 a1 rho delta TL t0 t1 : cereg rho ->
  crbty A (cenv_shift dshift rho) (dscons (dvar 0) (dcomp dshift delta)) TL ->
  crb A rho (dscons d0 delta) (ceval a0 rho delta) t0 ->
  crb A rho (dscons d1 delta) (ceval a1 rho delta) t1 ->
  crbty (TPath A a0 a1) rho delta (TPath TL t0 t1).
Proof.
  intros Gr (k & E) (k0 & E0) (k1 & E1).
  set (n := Nat.max k (Nat.max k0 k1)).
  assert (Hn : k <= n /\ k0 <= n /\ k1 <= n) by (unfold n; lia); clearbody n.
  exists (S n); cbn [readback_ty].
  assert (Hr : env_le (cat (cenv_shift dshift rho) k) (venv dshift (cat rho (S n))))
    by (intros j s; apply (cenv_mono_reg _ Gr j k (S n)); lia).
  destruct Hn as (Hk & Hk0 & Hk1).
  rewrite (readback_ty_le k n _ _ _ _ _ _ Hk Hr (seq_refl _) E).
  rewrite (readback_le k0 n _ _ _ _ _ _ _ _ Hk0 (cat_le _ k0 (S n) Gr ltac:(lia))
             (seq_refl _) (proj1 (fuel_mono k0 n Hk0) _ _ _ _ _
                             (cat_le _ k0 (S n) Gr ltac:(lia)) (seq_refl _)) E0).
  rewrite (readback_le k1 n _ _ _ _ _ _ _ _ Hk1 (cat_le _ k1 (S n) Gr ltac:(lia))
             (seq_refl _) (proj1 (fuel_mono k1 n Hk1) _ _ _ _ _
                             (cat_le _ k1 (S n) Gr ltac:(lia)) (seq_refl _)) E1).
  reflexivity.
Qed.

(** Equal type closures read back alike. *)
Theorem crbty_rel A : forall rho delta A' rho' delta', cereg rho -> cereg rho' ->
  cteq A rho delta A' rho' delta' -> exists T, crbty A rho delta T /\ crbty A' rho' delta' T.
Proof.
  induction A as [| A IHA B IHB | A IHA B IHB | A IHA a0 a1];
    intros rho delta A'' rho' delta' Gr Gr' T;
    destruct A'' as [| A' B' | A' B' | A' a0' a1']; simpl in T; try contradiction.
  - exists TBool; split; exists 1; reflexivity.
  - destruct (IHA rho delta A' rho' delta' Gr Gr') as (TA & HA & HA').
    { refine (cteq_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                (cteq_pi_dom _ _ _ _ _ _ _ _ (fun n => n) Gr Gr' T)); cregs;
        first [apply ceenv_ren_id | apply seq_refl]. }
    destruct T as (T1 & T2).
    assert (G1 : cereg (cenv_ren S (cenv_shift dvar rho))) by cregs.
    assert (G1' : cereg (cenv_ren S (cenv_shift dvar rho'))) by cregs.
    pose proof (cvar_rel _ _ _ _ _ _ (crefl A) G1 G1' (T1 S dvar)) as Hx.
    destruct (IHB _ _ _ _ _ (cereg_ccons _ _ (creg_cvar _ _ _ G1) G1)
                (cereg_ccons _ _ (creg_cvar _ _ _ G1') G1') (T2 S dvar _ _ Hx))
      as (TB & HB & HB').
    exists (TPi TA TB); split; apply crbty_pi; assumption.
  - destruct T as (T0 & _ & T1 & T2).
    destruct (IHA rho delta A' rho' delta' Gr Gr' T0) as (TA & HA & HA').
    assert (G1 : cereg (cenv_ren S (cenv_shift dvar rho))) by cregs.
    assert (G1' : cereg (cenv_ren S (cenv_shift dvar rho'))) by cregs.
    pose proof (cvar_rel _ _ _ _ _ _ (crefl A) G1 G1' (T1 S dvar)) as Hx.
    destruct (IHB _ _ _ _ _ (cereg_ccons _ _ (creg_cvar _ _ _ G1) G1)
                (cereg_ccons _ _ (creg_cvar _ _ _ G1') G1') (T2 S dvar _ _ Hx))
      as (TB & HB & HB').
    exists (TSigma TA TB); split; apply crbty_sigma; assumption.
  - destruct T as (L & T0 & T1 & E0 & E1).
    destruct (IHA _ _ _ _ _ (cereg_shift _ _ Gr) (cereg_shift _ _ Gr') (L dshift (dvar 0)))
      as (TL & HL & HL').
    destruct (crb_rel A _ _ _ _ _ _ _ Gr Gr' T0 E0) as (t0 & H0 & H0').
    destruct (crb_rel A _ _ _ _ _ _ _ Gr Gr' T1 E1) as (t1 & H1 & H1').
    exists (TPath TL t0 t1); split; apply crbty_path; assumption.
Qed.
