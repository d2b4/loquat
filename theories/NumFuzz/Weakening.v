(** Typing in NumFuzz is stable under weakening: a variable inserted
    at any index, at sensitivity zero, changes neither the type nor the
    sensitivities of a term.

    Source: Written here, following the weakening lemma of Kellison and
    Hsu (Numerical Fuzz: A Type System for Rounding Error Analysis,
    arXiv 2405.04612v2, Lemma 3.3, p. 9), for a variable inserted at a
    de Bruijn index rather than for a subenvironment, with the vectors
    at an index of `LibGrades/VectorsAt.v` as in `Graded/UsageSubst.v`.

    System: NumFuzz. Layer: syntactic metatheory.
    Dependencies: NumFuzz.Syntax, NumFuzz.Typing, Fuzz.Grade,
    Fuzz.Sensitivity, LibGrades.Grades, LibGrades.VectorsAt, Stdlib.

    License: MIT. *)

From Stdlib Require Import Arith List Lia.
From Loquat.LibGrades Require Grades VectorsAt.
From Loquat.Fuzz Require Import Grade.
From Loquat.Fuzz Require Sensitivity.
From Loquat.NumFuzz Require Import Syntax Typing.
Import ListNotations.

(** * Inserting a type at an index *)

(** [ins_ty k B G G'] when [G'] is [G] with [B] inserted at index [k]. *)
Inductive ins_ty : nat -> ty -> ctx -> ctx -> Prop :=
| ins_here B G : ins_ty 0 B G (B :: G)
| ins_there k A B G G' : ins_ty k B G G' -> ins_ty (S k) B (A :: G) (A :: G').

Lemma ins_ty_shift k B G G' : ins_ty k B G G' ->
  forall x, nth_error G' (shift_at k x) = nth_error G x.
Proof.
  induction 1; intros x; [reflexivity |].
  destruct x as [|x]; [reflexivity |].
  rewrite <- up_ren_shift_at. exact (IHins_ty x).
Qed.

Lemma ins_ty_at k B G G' : ins_ty k B G G' -> nth_error G' k = Some B.
Proof. induction 1; auto. Qed.

(** * Vectors at an index *)

Notation ins_at := (@VectorsAt.ins_at Sensitivity.sensitivities).

Lemma ins_at_shift k a (g : vec) x : ins_at k a g (shift_at k x) = g x.
Proof.
  unfold VectorsAt.ins_at, shift_at.
  destruct (Nat.ltb_spec x k).
  - now rewrite (proj2 (Nat.compare_lt_iff x k) H).
  - now rewrite (proj2 (Nat.compare_gt_iff (S x) k)) by lia.
Qed.

Lemma ins_at_vadd k (g d : vec) y :
  ins_at k gzero (vadd g d) y = vadd (ins_at k gzero g) (ins_at k gzero d) y.
Proof.
  unfold VectorsAt.ins_at, Grades.vadd.
  destruct (Nat.compare y k); [| reflexivity | reflexivity].
  symmetry. apply Grades.add_zero_l.
Qed.

Lemma ins_at_vscale k s (g : vec) y :
  ins_at k gzero (vscale s g) y = vscale s (ins_at k gzero g) y.
Proof.
  unfold VectorsAt.ins_at, Grades.vscale.
  destruct (Nat.compare y k); [| reflexivity | reflexivity].
  symmetry. apply Grades.mul_zero_r.
Qed.

(** The vector of a rule that scales one premise and adds another. *)
Lemma ins_at_comb k s (g d : vec) y :
  ins_at k gzero (vadd (vscale s g) d) y
  = vadd (vscale s (ins_at k gzero g)) (ins_at k gzero d) y.
Proof.
  unfold VectorsAt.ins_at, Grades.vadd, Grades.vscale.
  destruct (Nat.compare y k); [| reflexivity | reflexivity].
  now rewrite Grades.mul_zero_r, Grades.add_zero_l.
Qed.

Lemma ins_at_vle k (g d : vec) :
  vle g d -> vle (ins_at k gzero g) (ins_at k gzero d).
Proof.
  intros H y. unfold VectorsAt.ins_at.
  destruct (Nat.compare y k); [apply Grades.le_refl | apply H | apply H].
Qed.

Section Weakening.

Context {R Ops : Type} (op_ty : Ops -> ty) (eps : grade).
Local Notation tm := (tm R Ops).
Local Notation has_type := (@has_type R Ops op_ty eps).

(** * Typing at pointwise-equal vectors *)

Lemma has_type_eq G g d (e : tm) A :
  has_type G d e A -> (forall y, g y = d y) -> has_type G g e A.
Proof. intros H He. eapply T_weak; [exact H | now apply Grades.vle_eq]. Qed.

(** * Weakening *)

(** Under one binder, and under the two of [letpair], the inserted
    index moves up. *)
Lemma weaken_under G G' k X A s d (e : tm) C :
  (forall k' B G'', ins_ty k' B (A :: G) G'' ->
    has_type G'' (ins_at k' gzero (vcons s d)) (ren (shift_at k') e) C) ->
  ins_ty k X G G' ->
  has_type (A :: G') (vcons s (ins_at k gzero d))
    (ren (up_ren (shift_at k)) e) C.
Proof.
  intros IH Hins. rewrite (ren_ext _ _ _ (up_ren_shift_at k)).
  eapply has_type_eq; [apply (IH (S k) X (A :: G')); now constructor |].
  intros y. exact (VectorsAt.ins_at_cons k s d y).
Qed.

Lemma weaken_under2 G G' k X A A' s d (e : tm) C :
  (forall k' B G'', ins_ty k' B (A' :: A :: G) G'' ->
    has_type G'' (ins_at k' gzero (vcons s (vcons s d)))
      (ren (shift_at k') e) C) ->
  ins_ty k X G G' ->
  has_type (A' :: A :: G') (vcons s (vcons s (ins_at k gzero d)))
    (ren (up_ren (up_ren (shift_at k))) e) C.
Proof.
  intros IH Hins.
  rewrite (ren_ext _ _ _ (up_ren_ext _ _ (up_ren_shift_at k))).
  rewrite (ren_ext _ _ _ (up_ren_shift_at (S k))).
  eapply has_type_eq;
    [apply (IH (S (S k)) X (A' :: A :: G')); now repeat constructor |].
  intros y. transitivity (vcons s (ins_at (S k) gzero (vcons s d)) y).
  - destruct y as [|y]; [reflexivity |].
    exact (VectorsAt.ins_at_cons k s d y).
  - exact (VectorsAt.ins_at_cons (S k) s (vcons s d) y).
Qed.

Lemma typing_weaken_at G g (e : tm) A : has_type G g e A ->
  forall k B G', ins_ty k B G G' ->
  has_type G' (ins_at k gzero g) (ren (shift_at k) e) A.
Proof.
  induction 1; intros n X G' Hins; cbn [ren].
  - apply T_var; [rewrite (ins_ty_shift _ _ _ _ Hins); assumption |].
    rewrite ins_at_shift. assumption.
  - constructor.
  - constructor.
  - constructor. eapply weaken_under; eauto.
  - eapply has_type_eq; [econstructor; eauto using value_ren |].
    intros y. apply ins_at_vadd.
  - constructor; eauto using value_ren.
  - econstructor; eauto using value_ren.
  - econstructor; eauto using value_ren.
  - eapply has_type_eq; [econstructor; eauto using value_ren |].
    intros y. apply ins_at_vadd.
  - eapply has_type_eq;
      [econstructor; eauto using value_ren, weaken_under2 |].
    intros y. apply ins_at_comb.
  - constructor; eauto using value_ren.
  - constructor; eauto using value_ren.
  - eapply has_type_eq;
      [econstructor; eauto using value_ren, weaken_under |].
    intros y. apply ins_at_comb.
  - eapply has_type_eq; [econstructor; eauto using value_ren |].
    intros y. apply ins_at_vscale.
  - eapply has_type_eq;
      [econstructor; eauto using value_ren, weaken_under |].
    intros y. apply ins_at_comb.
  - eapply has_type_eq;
      [econstructor; eauto using value_ren, weaken_under |].
    intros y. apply ins_at_comb.
  - eapply T_sub; eauto.
  - constructor; eauto using value_ren.
  - constructor; eauto using value_ren.
  - eapply has_type_eq;
      [eapply T_bind; eauto using value_ren, weaken_under |].
    intros y. apply ins_at_comb.
  - constructor; eauto using value_ren.
  - eapply T_weak; [eauto | apply ins_at_vle; assumption].
Qed.

(** Weakening by a new variable 0. *)
Corollary typing_weaken G g (e : tm) A B :
  has_type G g e A -> has_type (B :: G) (vcons gzero g) (ren S e) A.
Proof.
  intros H. replace (ren S e) with (ren (shift_at 0) e)
    by (apply ren_ext; reflexivity).
  eapply has_type_eq; [apply (typing_weaken_at _ _ _ _ H 0 B); constructor |].
  intros [|y]; reflexivity.
Qed.

End Weakening.
