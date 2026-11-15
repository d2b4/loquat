(** Distinct type formers of C5 (part (n4b) of C5's Norm,
    docs/plans/c5-norm.md): under no cofibration hypotheses, types with
    different heads among [bool], Π, Σ, path types, the circle, the
    natural numbers, the empty type, unit, sums, identity types and the
    universes are never equal, and two universes that are equal have one
    level. Both sides of an equal pair are related by the completeness
    model at the identity substitution and the environment of reflected
    variables (NbeFundamentalEnv.v), whose relation has no clause
    between different heads. No inversion of type equality is used,
    which is needed since a decoding [TEl a] may equal a type of any
    head.

    Source: Written here, following C4's NbeDistinct.v
    (CartesianUniverses), at C5's five new type formers.

    System: CartesianTarget. Layer: algorithms.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianInterval_Conj Require Import Decision.
From Loquat.CartesianTarget Require Export NbeFundamentalEnv.
From Loquat.CartesianTarget Require Import NbeCanon Typing.
Import ListNotations.

(** * Heads of type formers *)

(** The head of a type former, a universe's with its level; decodings
    and Glue types have none, since they may equal a type of any head. *)
Definition former_head (A : ty) : option nat :=
  match A with
  | TBool => Some 0
  | TPi _ _ => Some 1
  | TSigma _ _ => Some 2
  | TPath _ _ _ => Some 3
  | TS1 => Some 4
  | TNat => Some 5
  | TEmpty => Some 6
  | TUnit => Some 7
  | TSum _ _ => Some 8
  | TId _ _ _ => Some 9
  | TU j => Some (10 + j)
  | _ => None
  end.

(** The relation at a type has no clause between different heads. *)
Lemma teq_former l A rho delta B rho' delta' R : teq l A rho delta B rho' delta' R ->
  forall n m, former_head A = Some n -> former_head B = Some m -> n = m.
Proof.
  intros D n m Ha Hb; destruct A, B; cbn in Ha, Hb; try discriminate;
    injection Ha as <-; injection Hb as <-; try reflexivity;
    inversion D; subst; reflexivity.
Qed.

(** * Distinct formers are not equal *)

Theorem ty_eq_former Gamma A B n m : ty_eq [] Gamma A B ->
  former_head A = Some n -> former_head B = Some m -> n = m.
Proof.
  intros H Ha Hb; destruct (cteq_at_env _ _ _ H) as (l & R & D).
  exact (teq_former _ _ _ _ _ _ _ _ D _ _ Ha Hb).
Qed.

Corollary ty_eq_U_level Gamma l j : ty_eq [] Gamma (TU l) (TU j) -> l = j.
Proof.
  intros H; pose proof (ty_eq_former _ _ _ _ _ H eq_refl eq_refl) as E; injection E as E; exact E.
Qed.

(** A Glue type off its cofibration is no type former. *)
Lemma ty_eq_glue_former Gamma c T f B X n : former_head X = Some n -> ~ entails [] c ->
  ~ ty_eq [] Gamma (TGlue c T f B) X.
Proof.
  intros HX Hc H; destruct (cteq_at_env _ _ _ H) as (l & R & D).
  assert (Hd : decide [] (csubst dvar c) = false).
  { rewrite csubst_id; destruct (decide [] c) eqn:E; [| reflexivity].
    exfalso; exact (Hc (decide_sound _ _ E)). }
  assert (Hh : chead X dvar) by (destruct X; try discriminate; exact I).
  destruct (teq_glue_off_chead _ _ _ _ _ _ _ _ _ _ _ _ Hd Hh D) as (a1 & T1 & f1 & B1 & E & _).
  subst X; discriminate HX.
Qed.

Corollary ty_eq_bool_pi Gamma A B : ~ ty_eq [] Gamma TBool (TPi A B).
Proof. intros H; discriminate (ty_eq_former _ _ _ _ _ H eq_refl eq_refl). Qed.

Corollary ty_eq_bool_U Gamma l : ~ ty_eq [] Gamma TBool (TU l).
Proof. intros H; discriminate (ty_eq_former _ _ _ _ _ H eq_refl eq_refl). Qed.

Corollary ty_eq_pi_sigma Gamma A B A' B' : ~ ty_eq [] Gamma (TPi A B) (TSigma A' B').
Proof. intros H; discriminate (ty_eq_former _ _ _ _ _ H eq_refl eq_refl). Qed.

Corollary ty_eq_path_s1 Gamma A a0 a1 : ~ ty_eq [] Gamma (TPath A a0 a1) TS1.
Proof. intros H; discriminate (ty_eq_former _ _ _ _ _ H eq_refl eq_refl). Qed.

(** Swan's identity type is not the path type, though they are
    equivalent. *)
Corollary ty_eq_id_path Gamma A a0 a1 A' a0' a1' : ~ ty_eq [] Gamma (TId A a0 a1) (TPath A' a0' a1').
Proof. intros H; discriminate (ty_eq_former _ _ _ _ _ H eq_refl eq_refl). Qed.

Corollary ty_eq_empty_unit Gamma : ~ ty_eq [] Gamma TEmpty TUnit.
Proof. intros H; discriminate (ty_eq_former _ _ _ _ _ H eq_refl eq_refl). Qed.

Corollary ty_eq_nat_sum Gamma A B : ~ ty_eq [] Gamma TNat (TSum A B).
Proof. intros H; discriminate (ty_eq_former _ _ _ _ _ H eq_refl eq_refl). Qed.
