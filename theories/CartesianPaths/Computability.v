(** Computability predicates for C1b, after Huber: a closed term is
    computable at [bool] when it is judgmentally equal to [true] or
    [false], and at a path type when each of its applications, at any
    dimension term and after any substitution of dimensions, is
    computable at the line's instance. The predicates are closed under
    substitution of dimensions, judgmental equality of terms and
    judgmental equality of types.

    Source: Written here, following Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, §3 (pp. 5–13): the predicates [I ⊩ u : A]
    (pp. 6–8), their monotonicity under substitutions [f : J → I]
    (Lemma 3.6, p. 10), and their invariance under forced equality of
    types (Lemma 3.8 (1), p. 10). Departures:
    - C1b's types are [bool] and path types, and have no reduction, so
      the predicates are defined by recursion on the number of path
      types nested in a type, which substitution preserves, rather than
      by induction-recursion; there are no levels.
    - A term is computable at [bool] when it is judgmentally equal to
      [true] or [false], not when every instance reduces to one; the
      instances follow, since judgmental equality is stable under
      substitution of dimensions (DimStability.v), and the constant is
      unique by C1b's consistency (Consistency.v). The paper's
      canonicity (Corollary 4.21, p. 29) is stated with judgmental
      equality too.
    - Forced equality of terms is not defined apart: at C1b's types it
      is computability of both sides and judgmental equality, which is
      what closure under judgmental equality gives. Forced equality of
      types is replaced by judgmental equality, inverted by
      Injectivity.v.
    - Terms are closed and judged under no cofibrations; the
      substitutions of dimensions are C1b's, of terms for de Bruijn
      indices, so a stage [I] is left implicit.

    System: CartesianPaths. Layer: semantic metatheory.
    Dependencies: CartesianPaths.Injectivity,
    CartesianPaths.Consistency, CartesianPaths.Examples,
    CartesianInterval.Semantics, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Arith Lia Wf_nat.
From Loquat.CartesianInterval Require Import Semantics.
From Loquat.CartesianPaths Require Export Injectivity Consistency.
From Loquat.CartesianPaths Require Import Examples.
Import ListNotations.

(** * The size of a type *)

(** The number of path types nested in a type, plus one. *)
Fixpoint ty_size (A : ty) : nat :=
  match A with
  | TBool => 1
  | TPath A _ _ => S (ty_size A)
  end.

Lemma ty_size_dsubst sigma A : ty_size (ty_dsubst sigma A) = ty_size A.
Proof. revert sigma; induction A; intros sigma; simpl; auto. Qed.

Lemma ty_size_subst tau A : ty_size (ty_subst tau A) = ty_size A.
Proof. revert tau; induction A; intros tau; simpl; auto. Qed.

Lemma size_ind (P : ty -> Prop) :
  (forall A, (forall B, ty_size B < ty_size A -> P B) -> P A) ->
  forall A, P A.
Proof. intros H; apply (induction_ltof1 _ ty_size P); intros A IH; apply H, IH. Qed.

(** * Laws of substitution of dimensions *)

Lemma dup_dscons rho rho' r n :
  dsubst (dscons r rho') (dup rho n) = dscons r (fun m => dsubst rho' (rho m)) n.
Proof.
  destruct n as [|n]; simpl; [reflexivity |].
  rewrite dsubst_comp; apply dsubst_ext; reflexivity.
Qed.

Lemma ty_dsubst_dup_dscons rho rho' r B :
  ty_dsubst (dscons r rho') (ty_dsubst (dup rho) B)
  = ty_dsubst (dscons r (fun m => dsubst rho' (rho m))) B.
Proof. rewrite ty_dsubst_comp; apply ty_dsubst_ext, dup_dscons. Qed.

Lemma ty_dsubst1_dup r rho B :
  ty_dsubst1 r (ty_dsubst (dup rho) B) = ty_dsubst (dscons r rho) B.
Proof.
  unfold ty_dsubst1; rewrite ty_dsubst_dup_dscons.
  apply ty_dsubst_ext; intros [|n]; simpl; [reflexivity | apply dsubst_id].
Qed.

(** Judgments without cofibrations or term variables are stable under
    substitution of dimensions. *)
Lemma ty_eq_nil_dsubst rho A B :
  ty_eq [] [] A B -> ty_eq [] [] (ty_dsubst rho A) (ty_dsubst rho B).
Proof. intros H; exact (proj1 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ H rho). Qed.

Lemma tm_eq_nil_dsubst rho t u A :
  tm_eq [] [] t u A ->
  tm_eq [] [] (tm_dsubst rho t) (tm_dsubst rho u) (ty_dsubst rho A).
Proof. intros H; exact (proj2 (proj2 (proj2 (proj2 judg_dsubst))) _ _ _ _ _ H rho). Qed.

(** * The predicates *)

Definition is_bool (c : tm) : Prop := c = ttrue \/ c = tfalse.

(** [computablen n A u], for [n] the size of [A]. *)
Fixpoint computablen (n : nat) (A : ty) (u : tm) : Prop :=
  match n with
  | 0 => False
  | S n =>
      match A with
      | TBool => exists c, is_bool c /\ tm_eq [] [] u c TBool
      | TPath B _ _ =>
          forall rho r,
            computablen n (ty_dsubst (dscons r rho) B)
              (papp (tm_dsubst rho u) r)
      end
  end.

(** The paper's [I ⊩ u : A]. *)
Definition computable (A : ty) (u : tm) : Prop := computablen (ty_size A) A u.

Lemma computable_bool u :
  computable TBool u <-> exists c, is_bool c /\ tm_eq [] [] u c TBool.
Proof. reflexivity. Qed.

Lemma computable_path B a0 a1 u :
  computable (TPath B a0 a1) u <->
  forall rho r,
    computable (ty_dsubst (dscons r rho) B) (papp (tm_dsubst rho u) r).
Proof.
  unfold computable; cbn [ty_size computablen].
  split; intros H rho r; specialize (H rho r);
    now rewrite ty_size_dsubst in *.
Qed.

(** * Booleans *)

Lemma bool_const_unique c c' :
  is_bool c -> is_bool c' -> tm_eq [] [] c c' TBool -> c = c'.
Proof.
  intros [-> | ->] [-> | ->] H; try reflexivity; exfalso; apply consistency;
    [assumption | now apply E_sym].
Qed.

Lemma computable_bool_canon u :
  computable TBool u ->
  tm_eq [] [] u ttrue TBool \/ tm_eq [] [] u tfalse TBool.
Proof. intros (c & [-> | ->] & H); auto. Qed.

(** * Closure *)

(** Monotonicity under substitution of dimensions (the paper's
    Lemma 3.6 (3)). *)
Theorem computable_dsubst A u rho :
  computable A u -> computable (ty_dsubst rho A) (tm_dsubst rho u).
Proof.
  destruct A as [| B a0 a1].
  - intros (c & Hc & H); exists c; split; [assumption |].
    replace c with (tm_dsubst rho c) by now destruct Hc as [-> | ->].
    exact (tm_eq_nil_dsubst rho _ _ _ H).
  - cbn [ty_dsubst]; rewrite !computable_path; intros H rho' r.
    rewrite ty_dsubst_dup_dscons, tm_dsubst_comp; apply H.
Qed.

(** Closure under judgmental equality, which stands for the paper's
    Expansion Lemma (Lemma 3.11, p. 13). *)
Theorem computable_tm_eq A u v :
  computable A u -> tm_eq [] [] u v A -> computable A v.
Proof.
  revert u v; induction A as [[| B a0 a1] IH] using size_ind; intros u v Hu Huv.
  - destruct Hu as (c & Hc & H); exists c; split; [assumption |].
    now apply E_trans with u; [apply E_sym |].
  - rewrite computable_path in *; intros rho r.
    apply (IH (ty_dsubst (dscons r rho) B)) with (papp (tm_dsubst rho u) r).
    + rewrite ty_size_dsubst; simpl; lia.
    + apply Hu.
    + rewrite <- ty_dsubst1_dup; eapply E_papp; [| apply Entailment.E_refl].
      exact (tm_eq_nil_dsubst rho _ _ _ Huv).
Qed.

(** Invariance under judgmental equality of types (the paper's
    Lemma 3.8 (1)). *)
Theorem computable_conv A B u :
  computable A u -> ty_eq [] [] A B -> computable B u.
Proof.
  revert B u; induction A as [[| A a0 a1] IH] using size_ind;
    intros [| B b0 b1] u Hu HAB.
  - exact Hu.
  - exfalso; exact (bool_path_neq _ _ _ _ _ consistent HAB).
  - exfalso; exact (bool_path_neq _ _ _ _ _ consistent (TE_sym _ _ _ _ HAB)).
  - destruct (path_eq_inv _ _ _ _ _ _ _ _ consistent HAB) as [HAB' _].
    rewrite computable_path in *; intros rho r.
    apply (IH (ty_dsubst (dscons r rho) A)).
    + rewrite ty_size_dsubst; simpl; lia.
    + apply Hu.
    + exact (ty_eq_nil_dsubst _ _ _ HAB').
Qed.

(** * Examples *)

Example computable_true : computable TBool ttrue.
Proof. exists ttrue; split; [now left | apply E_refl, T_true, C_nil]. Qed.

(** The constant path at [true] is computable: each of its
    applications is [true]. *)
Example computable_refl_true : computable (TPath TBool ttrue ttrue) refl_true.
Proof.
  apply computable_path; intros rho r; exists ttrue; split; [now left |].
  exact (E_path_beta [] [] TBool ttrue ttrue ttrue r refl_true_typed).
Qed.
