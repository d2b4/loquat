(** Grade vectors at a de Bruijn index: inserting a grade at an index
    and deleting one, how both commute with adding a variable, and the
    semiring identities that rearrange the vectors of a substitution.

    Source: Written here, following the substitution lemma for usage of
    Atkey (Syntax and Semantics of Quantitative Type Theory, LICS 2018,
    the author's copy: Lemma 2.5, p. 5), whose context [Γ1 + ρΓ2] the
    vectors at an index rearrange, stated for one variable at a de
    Bruijn index as in `Linear/Substitution.v`; moved on 2026-10-20 from
    `Graded/UsageSubst.v`, for NumFuzz's substitution lemma.

    System: LibGrades. Layer: syntactic metatheory.

    License: MIT. *)

From Stdlib Require Import Arith.
From Loquat.LibGrades Require Import Grades.

Section VectorsAt.
Context {R : semiring}.
Implicit Types (r a b c e x : R) (g d : @vec R).

(** Insert grade [a] at index [k], or delete index [k]. *)
Definition ins_at (k : nat) a g : vec :=
  fun y => match Nat.compare y k with
           | Lt => g y
           | Eq => a
           | Gt => g (pred y)
           end.

Definition del_at (k : nat) g : vec := fun y => if y <? k then g y else g (S y).

Lemma ins_at_cons k r g y :
  vcons r (ins_at k gzero g) y = ins_at (S k) gzero (vcons r g) y.
Proof.
  destruct y as [|y]; [reflexivity |]. unfold ins_at; simpl.
  destruct (Nat.compare y k) eqn:E; [reflexivity | reflexivity |].
  apply Nat.compare_gt_iff in E. destruct y; [inversion E | reflexivity].
Qed.

Lemma del_at_cons k r g d y :
  vadd (del_at (S k) (vcons r g)) (vscale (vcons r g (S k)) (vcons gzero d)) y
  = vcons r (vadd (del_at k g) (vscale (g k) d)) y.
Proof.
  destruct y as [|y]; unfold vadd, vscale, del_at; simpl.
  - now rewrite mul_zero_r, add_zero_r.
  - reflexivity.
Qed.

(** Rearrangements of the vectors of a substitution. *)

Lemma alg_app a b c e r x :
  gadd (gadd a (gmul c x)) (gmul r (gadd b (gmul e x))) =
  gadd (gadd a (gmul r b)) (gmul (gadd c (gmul r e)) x).
Proof. rewrite mul_add_l, mul_add_r, mul_assoc. apply add_swap. Qed.

Lemma alg_box a c r x :
  gmul r (gadd a (gmul c x)) = gadd (gmul r a) (gmul (gmul r c) x).
Proof. now rewrite mul_add_l, mul_assoc. Qed.

Lemma alg_letbox a b c e x :
  gadd (gadd a (gmul c x)) (gadd b (gmul e x)) =
  gadd (gadd a b) (gmul (gadd c e) x).
Proof. rewrite mul_add_r. apply add_swap. Qed.

End VectorsAt.
