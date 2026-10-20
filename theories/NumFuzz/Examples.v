(** Examples of NumFuzz's typing and reduction: a rounding sequenced
    with a second one, and an operation on a pair of numbers bound by
    [letin], each typed and run to its result.

    Source: Written here, following Kellison and Hsu (Numerical Fuzz: A
    Type System for Rounding Error Analysis, arXiv 2405.04612v2): the
    typing rules of Fig. 2, p. 8, and the evaluation rules of Fig. 3,
    p. 10, with the rounding step of Definition 4.16, p. 21.

    System: NumFuzz. Layer: specification.
    Dependencies: NumFuzz.Syntax, NumFuzz.Typing, Fuzz.Grade,
    LibGrades.Grades, Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibGrades Require Grades.
From Loquat.Fuzz Require Import Grade.
From Loquat.NumFuzz Require Import Syntax Typing.
Import ListNotations.

(** * Examples *)

Section Examples.

Context {R Ops : Type} (op_ty : Ops -> ty) (eps : grade).
Context (op_fun : Ops -> tm R Ops -> R) (rho : R -> R).

(** Rounding a number and then rounding the result again: the error
    of the first rounding is counted once, since the second uses its
    result once, and the second adds its own. *)
Definition round_twice (k : R) : tm R Ops :=
  letbind (rnd (const k)) (rnd (var 0)).

Example round_twice_typed k :
  has_type op_ty eps [] vzero (round_twice k)
    (TMon (gadd (gmul gone eps) eps) TNum).
Proof.
  apply T_weak with (g := vadd (vscale gone vzero) vzero).
  - eapply T_bind with (s := gone) (A := TNum).
    + apply T_rnd; constructor.
    + apply T_rnd; [constructor |].
      apply T_var; [reflexivity | apply le_refl].
  - apply Grades.vle_eq; intros y.
    cbv [Grades.vadd Grades.vscale Grades.vzero].
    now rewrite Grades.mul_zero_r, Grades.add_zero_l.
Qed.

Example round_twice_steps k :
  steps op_fun rho (round_twice k) (ret (const (rho (rho k)))).
Proof.
  unfold round_twice.
  econstructor 2; [apply S_bind, S_rnd |].
  econstructor 2; [apply S_bind_ret | cbn].
  econstructor 2; [apply S_rnd | constructor].
Qed.

(** An operation applied to a pair of numbers, its result bound by
    [letin] and returned. *)
Example op_let_typed o (k1 k2 : R) :
  op_ty o = TTensor TNum TNum ->
  has_type op_ty eps [] vzero
    (letin (op o (tpair (const k1) (const k2))) (ret (var 0)))
    (TMon gzero TNum).
Proof.
  intros Ho.
  apply T_weak with (g := vadd (vscale gone vzero) vzero).
  - apply T_let with (A := TNum); [discriminate | |].
    + apply T_op; [repeat constructor | rewrite Ho].
      apply T_weak with (g := vadd vzero vzero).
      * apply T_tpair; constructor.
      * apply Grades.vle_eq; intros y. apply Grades.add_zero_l.
    + apply T_ret; [constructor |].
      apply T_var; [reflexivity | apply le_refl].
  - apply Grades.vle_eq; intros y.
    cbv [Grades.vadd Grades.vscale Grades.vzero].
    now rewrite Grades.mul_zero_r, Grades.add_zero_l.
Qed.

Example op_let_steps o k1 k2 :
  steps op_fun rho
    (letin (op o (tpair (const k1) (const k2))) (ret (var 0)))
    (ret (const (op_fun o (tpair (const k1) (const k2))))).
Proof.
  econstructor 2; [apply S_let, S_op |].
  econstructor 2; [apply S_let_result; constructor | constructor].
Qed.

End Examples.
