(** The relations of two derivations of C4's gluing family (Gluing.v) at
    closures the completeness model relates agree: this file holds the
    agreement's statement and what its cases at every type former ask, the
    readings of two related closures and of two related computations. The
    cases are in GluingAgreeParts.v and the theorem in GluingAgreeFamily.v.
    Part (n4c3) of C4's Norm (docs/plans/c4-norm.md).

    Source: Written here, after McTT, theories/Core/Soundness/LogicalRelation/
    Lemmas.v at commit 2643df3 (MIT), whose [glu_univ_elem_per_univ_typ_iff]
    gives related closures the same relations; here the term relations
    are the same only at pairs the model relates, since a Glue clause
    reads [unglue] through its own closure.

    System: CartesianUniverses. Layer: algorithms.
    Dependencies: CartesianUniverses.GluingMove, CartesianUniverses.NbeCperStat,
    CartesianUniverses.NbeCtx, CartesianUniverses.NbeReflect,
    CartesianUniverses.NbeRegular, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Lia.
From Loquat.CartesianUniverses Require Export GluingMove.
From Loquat.CartesianUniverses Require Import NbeCperStat NbeCtx NbeReflect NbeRegular.
Import ListNotations.

(** * The agreement *)

(** Two closures' relations agree at a relation [R]: their types are the
    same, and their terms at pairs [R] relates. *)
Definition gagree (R : crel) (P : gtype) (E : gterm) (P' : gtype) (E' : gterm) : Prop :=
  gty_same P P' /\ forall Gamma T u c c', R c c' -> (E Gamma T u c <-> E' Gamma T u c').

Lemma gagree_by R P E P' E' Q F Q' F' : gty_same P Q -> gtm_same E F -> gty_same P' Q' -> gtm_same E' F' ->
  gty_same Q Q' -> (forall Gamma T u c c', R c c' -> (F Gamma T u c <-> F' Gamma T u c')) ->
  gagree R P E P' E'.
Proof.
  intros SP SE SP' SE' SQ SF; split.
  - exact (gty_same_by _ _ _ _ SP SP' SQ).
  - intros Gamma T u c c' H; rewrite (SE Gamma T u c), (SE' Gamma T u c'); exact (SF _ _ _ _ _ H).
Qed.

(** * Types *)

Lemma crbty_unique A rho delta N N' : cereg rho -> crbty A rho delta N -> crbty A rho delta N' -> N = N'.
Proof.
  intros Gr (m1 & H1) (m2 & H2).
  assert (L1 : m1 <= Nat.max m1 m2) by lia; assert (L2 : m2 <= Nat.max m1 m2) by lia.
  pose proof (readback_ty_le _ _ _ _ (cat rho (Nat.max m1 m2)) _ delta _ L1 (cat_le _ _ _ Gr L1) (seq_refl _) H1) as E1.
  pose proof (readback_ty_le _ _ _ _ (cat rho (Nat.max m1 m2)) _ delta _ L2 (cat_le _ _ _ Gr L2) (seq_refl _) H2) as E2.
  congruence.
Qed.

(** Related closures read back as one type, so the same types are related
    to them. *)
Lemma tyof_teq l A rho delta A' rho' delta' : cereg rho -> cereg rho' -> cteq l A rho delta A' rho' delta' ->
  gty_same (tyof A rho delta) (tyof A' rho' delta').
Proof.
  intros Gr Gr' D Gamma T; destruct (cteq_crbty _ _ _ _ _ _ _ Gr Gr' D) as (N & H & H').
  split; intros (N0 & Hm & Hr); exists N0; (split; [| exact Hr]).
  - rewrite <- (crbty_unique _ _ _ _ _ Gr H Hm); exact H'.
  - rewrite <- (crbty_unique _ _ _ _ _ Gr' H' Hm); exact H.
Qed.

Lemma gbase_dir A rho delta A' rho' delta' Gamma T u c c' : gty_same (tyof A rho delta) (tyof A' rho' delta') ->
  creg c' -> gbase A rho delta Gamma T u c -> gbase A' rho' delta' Gamma T u c'.
Proof. intros S Rc' (_ & Hu & Ht); exact (conj Rc' (conj Hu (proj1 (S _ _) Ht))). Qed.

(** * Terms *)

Lemma ne_of_abort Gamma u e A : ne_of Gamma u e A -> e <> abort.
Proof. induction 1; try discriminate; assumption. Qed.

Lemma nf_of_abort Gamma T u t : nf_of Gamma T u t -> t <> abort.
Proof. induction 1; try discriminate; try assumption; eapply ne_of_abort; eassumption. Qed.

(** A term glued to a computation at normal forms is glued to one that
    reads the same normal form: no normal form is the reading of a value
    that is no normal form, [abort]. *)
Lemma gnf_cnf Gamma T u c c' x : cmono c' -> cnf c dvar x -> cnf c' dvar x ->
  gnf Gamma T u c -> gnf Gamma T u c'.
Proof.
  intros M (m1 & H1) (m2 & H2) H.
  assert (Hx : nf_of Gamma T u x) by (apply (proj2 (H m1)); exact (H1 m1 (le_n _))).
  intros m; assert (L : m <= Nat.max m m2) by lia.
  pose proof (M _ _ L dvar) as Le; pose proof (H2 (Nat.max m m2) ltac:(lia)) as Hk; cbn beta in Hk.
  split.
  - destruct (c' (Nat.max m m2) dvar) eqn:Ek; cbn in Hk;
      try (injection Hk as <-; exfalso; exact (nf_of_abort _ _ _ _ Hx eq_refl)); try discriminate.
    all: destruct (c' m dvar); cbn in Le |- *; easy.
  - intros t Ht; pose proof (rnfo_le _ _ t Le Ht) as Et; rewrite Hk in Et.
    injection Et as ->; exact Hx.
Qed.

(** * Examples *)

Example gagree_self R P E : gagree (fun c c' => c = c' /\ R c c') P E P E.
Proof. split; [apply gty_same_refl | intros Gamma T u c c' [<- _]; reflexivity]. Qed.
