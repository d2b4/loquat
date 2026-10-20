(** Typing in NumFuzz is stable under substituting a value for a
    variable: the term keeps its type, and the value's sensitivities
    are scaled by the term's sensitivity to the variable it replaces.

    Source: Written here, following the substitution lemma of Kellison
    and Hsu (Numerical Fuzz: A Type System for Rounding Error Analysis,
    arXiv 2405.04612v2, Lemma 3.4, p. 10), which substitutes closed
    values; here the values may be open, and the vectors follow the
    substitution lemma for usage of Atkey (Syntax and Semantics of
    Quantitative Type Theory, LICS 2018) as `Graded/UsageSubst.v`
    states it, for one variable at a de Bruijn index.

    System: NumFuzz. Layer: syntactic metatheory.
    Dependencies: NumFuzz.Syntax, NumFuzz.Sigma, NumFuzz.Typing,
    NumFuzz.Weakening, Fuzz.Grade, Fuzz.Sensitivity, LibGrades.Grades,
    LibGrades.VectorsAt, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith List Lia.
From Loquat.LibGrades Require Grades VectorsAt.
From Loquat.Fuzz Require Import Grade.
From Loquat.Fuzz Require Sensitivity.
From Loquat.NumFuzz Require Import Syntax Sigma Typing Weakening.
Import ListNotations.

Notation del_at := (@VectorsAt.del_at Sensitivity.sensitivities).

(** * Variables around a deleted index *)

Lemma ins_ty_lt k X G G' y :
  ins_ty k X G G' -> y < k -> nth_error G' y = nth_error G y.
Proof.
  intros H Hy. rewrite <- (ins_ty_shift _ _ _ _ H y). unfold shift_at.
  now replace (y <? k) with true by (symmetry; apply Nat.ltb_lt; lia).
Qed.

Lemma ins_ty_gt k X G G' y :
  ins_ty k X G G' -> k < y -> nth_error G' y = nth_error G (pred y).
Proof.
  intros H Hy. rewrite <- (ins_ty_shift _ _ _ _ H (pred y)). unfold shift_at.
  replace (pred y <? k) with false by (symmetry; apply Nat.ltb_ge; lia).
  f_equal. lia.
Qed.

(** * Grades *)

Lemma le_add_r (a b : grade) : gle a (gadd a b).
Proof.
  rewrite add_comm, <- (add_zero_l a) at 1.
  apply add_mono; [apply le_zero | apply le_refl].
Qed.

(** The vector of a rule that scales one premise and adds another. *)
Lemma alg_comb (a b c e r x : grade) :
  gadd (gmul r (gadd b (gmul e x))) (gadd a (gmul c x)) =
  gadd (gadd (gmul r b) a) (gmul (gadd (gmul r e) c) x).
Proof.
  rewrite mul_add_l, mul_assoc, mul_add_r.
  apply (Grades.add_swap (R := Sensitivity.sensitivities)).
Qed.

(** A pointwise equation of vectors, read off one of the identities of
    grades in each of the two cases of [del_at]. *)
Ltac vec_pointwise n lemma :=
  intros z; unfold Grades.vadd, Grades.vscale, VectorsAt.del_at;
  destruct (z <? n); symmetry; apply lemma.

Section Substitution.

Context {R Ops : Type} (op_ty : Ops -> ty) (eps : grade).
Local Notation tm := (tm R Ops).
Local Notation has_type := (@has_type R Ops op_ty eps).
Implicit Types (e f v w : tm).

(** * Substitution at an index *)

Definition subst_at (k : nat) v (y : nat) : tm :=
  match Nat.compare y k with
  | Lt => var y
  | Eq => v
  | Gt => var (pred y)
  end.

Lemma up_subst_at k v y : up (subst_at k v) y = subst_at (S k) (ren S v) y.
Proof.
  destruct y as [|y]; [reflexivity |]. unfold up, subst_at; simpl.
  destruct (Nat.compare y k) eqn:E; [reflexivity | reflexivity |].
  apply Nat.compare_gt_iff in E. destruct y; [inversion E | reflexivity].
Qed.

Lemma value_subst_at k v : value v -> forall y, value (subst_at k v y).
Proof.
  intros Hv y. unfold subst_at.
  destruct (Nat.compare y k); auto using value.
Qed.

(** Under one binder, and under the two of [letpair], the index moves
    up and the value is weakened. *)
Lemma subst_under G G' k X A s dd e C v d :
  (forall k' X' G'' v' d', ins_ty k' X' G'' (A :: G) -> value v' ->
    has_type G'' d' v' X' ->
    has_type G'' (vadd (del_at k' (vcons s dd)) (vscale (vcons s dd k') d'))
      (subst (subst_at k' v') e) C) ->
  ins_ty k X G' G -> value v -> has_type G' d v X ->
  has_type (A :: G') (vcons s (vadd (del_at k dd) (vscale (dd k) d)))
    (subst (up (subst_at k v)) e) C.
Proof.
  intros IH Hins Hv Hd. rewrite (subst_ext _ _ _ (up_subst_at k v)).
  eapply has_type_eq.
  - apply (IH (S k) X (A :: G') (ren S v) (vcons gzero d));
      [now constructor | now apply value_ren | now apply typing_weaken].
  - intros y. symmetry. exact (VectorsAt.del_at_cons k s dd d y).
Qed.

Lemma subst_under2 G G' k X A A' s dd e C v d :
  (forall k' X' G'' v' d', ins_ty k' X' G'' (A' :: A :: G) -> value v' ->
    has_type G'' d' v' X' ->
    has_type G''
      (vadd (del_at k' (vcons s (vcons s dd)))
        (vscale (vcons s (vcons s dd) k') d'))
      (subst (subst_at k' v') e) C) ->
  ins_ty k X G' G -> value v -> has_type G' d v X ->
  has_type (A' :: A :: G')
    (vcons s (vcons s (vadd (del_at k dd) (vscale (dd k) d))))
    (subst (up (up (subst_at k v))) e) C.
Proof.
  intros IH Hins Hv Hd.
  rewrite (subst_ext _ _ _ (up_ext _ _ (up_subst_at k v))).
  rewrite (subst_ext _ _ _ (up_subst_at (S k) (ren S v))).
  eapply has_type_eq.
  - apply (IH (S (S k)) X (A' :: A :: G') (ren S (ren S v))
      (vcons gzero (vcons gzero d)));
      [now repeat constructor | now repeat apply value_ren |
       now repeat apply typing_weaken].
  - intros y. symmetry.
    transitivity (vcons s (vadd (del_at (S k) (vcons s dd))
      (vscale (vcons s dd (S k)) (vcons gzero d))) y).
    + exact (VectorsAt.del_at_cons (S k) s (vcons s dd) (vcons gzero d) y).
    + destruct y as [|y]; [reflexivity |].
      exact (VectorsAt.del_at_cons k s dd d y).
Qed.

(** * Substitution *)

Lemma typing_subst_at G g e A : has_type G g e A ->
  forall k X G' v d, ins_ty k X G' G -> value v -> has_type G' d v X ->
  has_type G' (vadd (del_at k g) (vscale (g k) d)) (subst (subst_at k v) e) A.
Proof.
  induction 1; intros n Y G' u dd Hins Hu Hd; cbn [subst].
  (* The rules whose premises share the vector of their conclusion. *)
  all: try solve [econstructor; eauto using value_subst, value_subst_at].
  (* The rules that add, scale, or scale and add, their premises'
     vectors. *)
  all: try solve [eapply has_type_eq;
    [econstructor; eauto using value_subst, value_subst_at |
     vec_pointwise n (@VectorsAt.alg_letbox Sensitivity.sensitivities)]].
  all: try solve [eapply has_type_eq;
    [econstructor; eauto using value_subst, value_subst_at |
     vec_pointwise n (@VectorsAt.alg_box Sensitivity.sensitivities)]].
  2: solve [constructor; eapply subst_under; eauto].
  2-6: eapply has_type_eq;
    [econstructor; eauto using value_subst, value_subst_at,
       subst_under, subst_under2 |
     vec_pointwise n alg_comb].
  (* [T_weak]. *)
  2: { eapply T_weak; [eauto |]. intros z.
       unfold Grades.vadd, Grades.vscale, VectorsAt.del_at.
       apply add_mono; [destruct (z <? n); apply H0 |].
       apply mul_mono; [apply H0 | apply le_refl]. }
  (* [T_var]: the substituted variable, one below it, one above. *)
  unfold subst_at. destruct (Nat.compare_spec x n) as [-> | Hx | Hx].
  - rewrite (ins_ty_at _ _ _ _ Hins) in H. injection H as <-.
    eapply T_weak; [exact Hd |]. intros z. unfold Grades.vadd, Grades.vscale.
    rewrite add_comm. eapply le_trans; [| apply le_add_r].
    rewrite <- (mul_one_l (dd z)) at 1.
    apply mul_mono; [exact H0 | apply le_refl].
  - apply T_var; [rewrite <- (ins_ty_lt _ _ _ _ _ Hins Hx); exact H |].
    unfold Grades.vadd, Grades.vscale, VectorsAt.del_at.
    replace (x <? n) with true by (symmetry; apply Nat.ltb_lt; lia).
    eapply le_trans; [exact H0 | apply le_add_r].
  - apply T_var; [rewrite <- (ins_ty_gt _ _ _ _ _ Hins Hx); exact H |].
    unfold Grades.vadd, Grades.vscale, VectorsAt.del_at.
    replace (pred x <? n) with false by (symmetry; apply Nat.ltb_ge; lia).
    replace (S (pred x)) with x by lia.
    eapply le_trans; [exact H0 | apply le_add_r].
Qed.

(** Substitution for index 0, the [S_beta] step's. *)
Corollary typing_subst1 G g s e v d A B :
  has_type (A :: G) (vcons s g) e B -> value v -> has_type G d v A ->
  has_type G (vadd g (vscale s d)) (subst1 v e) B.
Proof.
  intros He Hv Hd. unfold subst1.
  replace (subst (scons v var) e) with (subst (subst_at 0 v) e)
    by (apply subst_ext; intros [|y]; reflexivity).
  eapply has_type_eq;
    [apply (typing_subst_at _ _ _ _ He 0 A G v d); auto; constructor |].
  intros y. reflexivity.
Qed.

(** Substitution for indices 1 and 0, the [S_letpair] step's: the two
    values are used as often as the pair was. *)
Corollary typing_subst2 G g s e v w d1 d2 A B C :
  has_type (B :: A :: G) (vcons s (vcons s g)) e C ->
  value v -> value w -> has_type G d1 v A -> has_type G d2 w B ->
  has_type G (vadd g (vscale s (vadd d1 d2))) (subst2 v w e) C.
Proof.
  intros He Hv Hw Hd1 Hd2.
  assert (E : subst2 v w e = subst1 v (subst (subst_at 0 (ren S w)) e)).
  { unfold subst2, subst1. symmetry. apply subst_subst_ext.
    intros [|[|y]]; cbn; [| reflexivity | reflexivity].
    rewrite subst_ren. apply subst_id_ext. reflexivity. }
  rewrite E. eapply has_type_eq.
  - apply (typing_subst1 G (vadd g (vscale s d2)) s _ v d1 A);
      [| exact Hv | exact Hd1].
    eapply has_type_eq;
      [apply (typing_subst_at _ _ _ _ He 0 B (A :: G) (ren S w)
                (vcons gzero d2));
       [constructor | now apply value_ren | now apply typing_weaken] |].
    intros [|y]; [| reflexivity].
    unfold Grades.vadd, Grades.vscale, VectorsAt.del_at. cbn -[gadd gmul].
    now rewrite mul_zero_r, add_comm, add_zero_l.
  - intros y. unfold Grades.vadd, Grades.vscale.
    rewrite mul_add_l, <- add_assoc, (add_comm (gmul s (d1 y))).
    reflexivity.
Qed.

End Substitution.
