(** Typing and reduction for NumFuzz. One judgment gives a term its
    type and its sensitivity to each variable, since the rounding error
    of a sequenced computation depends on that sensitivity; reduction
    rounds numbers with a given function, the identity for the ideal
    semantics and a rounding function for the floating-point one.

    Source: Written here, following Kellison and Hsu (Numerical Fuzz: A
    Type System for Rounding Error Analysis, arXiv 2405.04612v2): the
    typing rules of §3.2, Fig. 2, p. 8, with an environment read as a
    list of types and a vector of sensitivities, as the sensitivity
    vectors of `Fuzz/Sensitivity.v`, so that the sum of two environments
    is always defined; the evaluation rules of §3.3, Fig. 3, p. 10; and
    the ideal and floating-point steps of rounding of §4.4, Definition
    4.16, p. 21. It departs from the paper in three places. Typing has
    a rule that raises sensitivities, where the paper proves weakening
    (Lemma 3.3, p. 9). Reduction always rounds, with the given function:
    the paper's first semantics, in which a rounding is a value that
    does not step, is not stated. And a [letin] whose bound term is a
    result substitutes it, a rule Fig. 3 omits although its termination
    theorem (Theorem 3.5, p. 10) needs it. The paper's rule for a
    rounding inside a sequence is written as its own step, so that
    reduction stays deterministic.

    System: NumFuzz. Layer: specification.
    Dependencies: NumFuzz.Syntax, Fuzz.Grade, Fuzz.Sensitivity,
    LibGrades.Grades, Stdlib.

    License: MIT. *)

From Stdlib Require Import List Relations.
From Loquat.LibGrades Require Grades.
From Loquat.Fuzz Require Import Grade.
From Loquat.Fuzz Require Sensitivity.
From Loquat.NumFuzz Require Import Syntax.
Import ListNotations.

(** * Sensitivity vectors *)

(** A vector gives a sensitivity to every de Bruijn index; indices
    outside a context get [gzero]. The vectors are those of
    `LibGrades/Grades.v`, at Fuzz's semiring of sensitivities. *)
Notation vec := (@Grades.vec Sensitivity.sensitivities).
Notation vzero := (@Grades.vzero Sensitivity.sensitivities).
Notation vunit := (@Grades.vunit Sensitivity.sensitivities).
Notation vadd := (@Grades.vadd Sensitivity.sensitivities).
Notation vscale := (@Grades.vscale Sensitivity.sensitivities).
Notation vcons := (@Grades.vcons Sensitivity.sensitivities).
Notation vle := (@Grades.vle Sensitivity.sensitivities).

Definition ctx := list ty.

Section Typing.

Context {R Ops : Type}.

(** The signature types each operation [o] as a 1-sensitive function
    from [op_ty o] to numbers, and [eps] bounds the error of one
    rounding. *)
Variable op_ty : Ops -> ty.
Variable eps : grade.

Local Notation tm := (tm R Ops).

(** * Typing *)

(** [has_type G g e A]: under the types [G], [e] has type [A] and is
    at most [g x]-sensitive in each variable [x]. Where Fig. 2 writes
    [Γ + Θ] the environments share their types and add their vectors,
    and [s * Γ] scales a vector. [T_sub] loosens an error bound and
    [T_weak] raises sensitivities. *)
Inductive has_type (G : ctx) : vec -> tm -> ty -> Prop :=
| T_var g x A :
    nth_error G x = Some A -> gle gone (g x) ->
    has_type G g (var x) A
| T_unit g :
    has_type G g unit TUnit
| T_const g k :
    has_type G g (const k) TNum
| T_lam g A B e :
    has_type (A :: G) (vcons gone g) e B ->
    has_type G g (lam A e) (TArr A B)
| T_app g d A B v w :
    value v -> value w ->
    has_type G g v (TArr A B) -> has_type G d w A ->
    has_type G (vadd g d) (app v w) B
| T_wpair g A B v w :
    value v -> value w ->
    has_type G g v A -> has_type G g w B ->
    has_type G g (wpair v w) (TWith A B)
| T_fst g A B v :
    value v -> has_type G g v (TWith A B) ->
    has_type G g (fst v) A
| T_snd g A B v :
    value v -> has_type G g v (TWith A B) ->
    has_type G g (snd v) B
| T_tpair g d A B v w :
    value v -> value w ->
    has_type G g v A -> has_type G d w B ->
    has_type G (vadd g d) (tpair v w) (TTensor A B)
| T_letpair g d s A B C v e :
    value v -> has_type G g v (TTensor A B) ->
    has_type (B :: A :: G) (vcons s (vcons s d)) e C ->
    has_type G (vadd (vscale s g) d) (letpair v e) C
| T_inl g A B v :
    value v -> has_type G g v A ->
    has_type G g (inl v) (TSum A B)
| T_inr g A B v :
    value v -> has_type G g v B ->
    has_type G g (inr v) (TSum A B)
| T_case g d s A B C v e f :
    value v -> s <> gzero -> has_type G g v (TSum A B) ->
    has_type (A :: G) (vcons s d) e C ->
    has_type (B :: G) (vcons s d) f C ->
    has_type G (vadd (vscale s g) d) (case v e f) C
| T_box g s A v :
    value v -> has_type G g v A ->
    has_type G (vscale s g) (box s v) (TBang s A)
| T_letbox g d s t A C v e :
    value v -> has_type G g v (TBang s A) ->
    has_type (A :: G) (vcons (gmul t s) d) e C ->
    has_type G (vadd (vscale t g) d) (letbox v e) C
| T_let g d s A C e f :
    s <> gzero -> has_type G g e A ->
    has_type (A :: G) (vcons s d) f C ->
    has_type G (vadd (vscale s g) d) (letin e f) C
| T_sub g q r A e :
    has_type G g e (TMon q A) -> gle q r ->
    has_type G g e (TMon r A)
| T_ret g A v :
    value v -> has_type G g v A ->
    has_type G g (ret v) (TMon gzero A)
| T_rnd g v :
    value v -> has_type G g v TNum ->
    has_type G g (rnd v) (TMon eps TNum)
| T_bind g d s r q A B v f :
    value v -> has_type G g v (TMon r A) ->
    has_type (A :: G) (vcons s d) f (TMon q B) ->
    has_type G (vadd (vscale s g) d) (letbind v f)
      (TMon (gadd (gmul s r) q) B)
| T_op g o v :
    value v -> has_type G g v (op_ty o) ->
    has_type G g (op o v) TNum
| T_weak g g' A e :
    has_type G g e A -> vle g g' ->
    has_type G g' e A.

End Typing.

Section Reduction.

Context {R Ops : Type}.

(** Each operation computes a number from its argument, and [rho]
    rounds a number. *)
Variable op_fun : Ops -> tm R Ops -> R.
Variable rho : R -> R.

Local Notation tm := (tm R Ops).

(** * Results and reduction *)

(** The values that do not step: all but the roundings and the
    sequences that start with one. *)
Inductive result : tm -> Prop :=
| r_unit : result unit
| r_const k : result (const k)
| r_wpair v w : value v -> value w -> result (wpair v w)
| r_tpair v w : value v -> value w -> result (tpair v w)
| r_inl v : value v -> result (inl v)
| r_inr v : value v -> result (inr v)
| r_lam A e : result (lam A e)
| r_box s v : value v -> result (box s v)
| r_ret v : value v -> result (ret v).

(** [S_bind_assoc] reassociates a sequence; the third argument moves
    under one more binder, so its free variables past index 0 shift
    by one. *)
Inductive step : tm -> tm -> Prop :=
| S_fst v w :
    step (fst (wpair v w)) v
| S_snd v w :
    step (snd (wpair v w)) w
| S_op o v :
    step (op o v) (const (op_fun o v))
| S_beta A e v :
    step (app (lam A e) v) (subst1 v e)
| S_letpair v w e :
    step (letpair (tpair v w) e) (subst2 v w e)
| S_letbox s v e :
    step (letbox (box s v) e) (subst1 v e)
| S_case_inl v e f :
    step (case (inl v) e f) (subst1 v e)
| S_case_inr v e f :
    step (case (inr v) e f) (subst1 v f)
| S_bind_ret v f :
    step (letbind (ret v) f) (subst1 v f)
| S_bind_assoc v f g :
    step (letbind (letbind v f) g)
      (letbind v (letbind f (ren (up_ren S) g)))
| S_rnd k :
    step (rnd (const k)) (ret (const (rho k)))
| S_bind_rnd k f :
    step (letbind (rnd (const k)) f) (letbind (ret (const (rho k))) f)
| S_let e e' f :
    step e e' -> step (letin e f) (letin e' f)
| S_let_result v f :
    result v -> step (letin v f) (subst1 v f).

(** Reflexive-transitive closure of [step]. *)
Definition steps : tm -> tm -> Prop := clos_refl_trans_1n tm step.

End Reduction.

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
    + constructor; constructor.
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
  econstructor 2; [apply S_bind_rnd |].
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
