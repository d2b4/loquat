(** Readback, eventual definedness and type readback at [nat], the
    empty type and unit in C5's completeness model, the statements of
    NbeReflect.v that NbeReflectNat.v leaves, and with them the motive
    [cstat] of NbeStat.v at each type. A part of C5's Norm
    (docs/plans/c5-norm.md).

    Source: Written here, following C4's NbeReflectBool.v and NbeStat.v
    (CartesianUniverses), their statements at [bool], whose headers give
    the sources. Departure: C4 has none of these types. Readback at
    [nat] and the empty type reads the normal form, as at [bool]; at
    unit it reads [tstar] wherever the computation is defined.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import Lia.
From Loquat.CartesianTarget Require Export NbeStat NbeReflectNat.

(** * Readback, definedness and type readback *)

Lemma crb_nat rho delta rho' delta' R : releq R nat_rel -> crb_at TNat rho delta TNat rho' delta' R.
Proof.
  intros HR c c' Hc; apply HR in Hc; destruct Hc as (_ & _ & _ & _ & P).
  destruct (P dvar) as (t & (m & Hm) & (m' & Hm')).
  exists t; split; [exists (S m) | exists (S m')]; simpl; [apply Hm | apply Hm']; lia.
Qed.

Lemma crb_empty rho delta rho' delta' R : releq R empty_rel -> crb_at TEmpty rho delta TEmpty rho' delta' R.
Proof.
  intros HR c c' Hc; apply HR in Hc; destruct Hc as (_ & _ & _ & _ & P).
  destruct (P dvar) as (t & (m & Hm) & (m' & Hm')).
  exists t; split; [exists (S m) | exists (S m')]; simpl; [apply Hm | apply Hm']; lia.
Qed.

Lemma crb_unit rho delta rho' delta' R : releq R unit_rel -> crb_at TUnit rho delta TUnit rho' delta' R.
Proof.
  intros HR c c' Hc; apply HR in Hc; destruct Hc as (_ & _ & P).
  destruct (P dvar) as ((m & Hm) & (m' & Hm')).
  exists tstar; split; [exists (S m) | exists (S m')]; simpl.
  - specialize (Hm (S m) ltac:(lia)); destruct (c (S m) dvar); simpl in Hm; try discriminate; reflexivity.
  - specialize (Hm' (S m') ltac:(lia)); destruct (c' (S m') dvar); simpl in Hm'; try discriminate; reflexivity.
Qed.

Lemma cdef_nat R : releq R nat_rel -> cdef_at R.
Proof.
  intros HR c c' Hc sigma; apply HR in Hc; destruct Hc as (_ & _ & _ & _ & P).
  destruct (P sigma) as (t & (m & Hm) & _); exists m; intros E.
  specialize (Hm m (le_n m)); rewrite E in Hm; discriminate.
Qed.

Lemma cdef_empty R : releq R empty_rel -> cdef_at R.
Proof.
  intros HR c c' Hc sigma; apply HR in Hc; destruct Hc as (_ & _ & _ & _ & P).
  destruct (P sigma) as (t & (m & Hm) & _); exists m; intros E.
  specialize (Hm m (le_n m)); rewrite E in Hm; discriminate.
Qed.

Lemma cdef_unit R : releq R unit_rel -> cdef_at R.
Proof.
  intros HR c c' Hc sigma; apply HR in Hc; destruct Hc as (_ & _ & P).
  destruct (P sigma) as ((m & Hm) & _); exists m; intros E.
  specialize (Hm m (le_n m)); rewrite E in Hm; discriminate.
Qed.

Lemma crbty_nat rho delta rho' delta' : crbty_at TNat rho delta TNat rho' delta'.
Proof. exists TNat; split; exists 1; reflexivity. Qed.

Lemma crbty_empty rho delta rho' delta' : crbty_at TEmpty rho delta TEmpty rho' delta'.
Proof. exists TEmpty; split; exists 1; reflexivity. Qed.

Lemma crbty_unit rho delta rho' delta' : crbty_at TUnit rho delta TUnit rho' delta'.
Proof. exists TUnit; split; exists 1; reflexivity. Qed.

(** * The motive *)

Section Stat.

Variables (l : nat) (U : nat -> crel).

Hypothesis U_creg : forall j, j < l -> forall c c', U j c c' -> creg c /\ creg c'.

Lemma cstat_nat rho delta R : releq R nat_rel -> cstat l U TNat rho delta R.
Proof.
  intros HR; split; [exact (crefl_nat l U _ _ _ HR) | split; [exact (cglue_nat l U _ _ _ HR) |
    split; [exact (cdef_nat _ HR) |]]].
  apply (crb_every_head l U U_creg); [exact I |]; intros Y rY dY RY D G Hh.
  inversion D; subst; try lhead_contra Hh.
  split; [apply crb_nat; assumption | apply crbty_nat].
Qed.

Lemma cstat_empty rho delta R : releq R empty_rel -> cstat l U TEmpty rho delta R.
Proof.
  intros HR; split; [exact (crefl_empty l U _ _ _ HR) | split; [exact (cglue_empty l U _ _ _ HR) |
    split; [exact (cdef_empty _ HR) |]]].
  apply (crb_every_head l U U_creg); [exact I |]; intros Y rY dY RY D G Hh.
  inversion D; subst; try lhead_contra Hh.
  split; [apply crb_empty; assumption | apply crbty_empty].
Qed.

Lemma cstat_unit rho delta R : releq R unit_rel -> cstat l U TUnit rho delta R.
Proof.
  intros HR; split; [exact (crefl_unit l U _ _ _ HR) | split; [exact (cglue_unit l U _ _ _ HR) |
    split; [exact (cdef_unit _ HR) |]]].
  apply (crb_every_head l U U_creg); [exact I |]; intros Y rY dY RY D G Hh.
  inversion D; subst; try lhead_contra Hh.
  split; [apply crb_unit; assumption | apply crbty_unit].
Qed.

End Stat.

(** * Examples *)

(** A computation reading [tstar] at every stage reads back to [tstar]
    at unit. *)
Example crb_unit_star rho delta c : unit_rel c c -> crb TUnit rho delta c tstar.
Proof.
  intros (_ & _ & P); destruct (proj1 (P dvar)) as (m & Hm); exists (S m); simpl.
  specialize (Hm (S m) ltac:(lia)); destruct (c (S m) dvar); simpl in Hm; try discriminate; reflexivity.
Qed.
