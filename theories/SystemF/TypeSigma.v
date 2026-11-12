(** Composition laws of renaming and substitution on System F types, and
    the equations between them that the stability proofs use.

    Source: Written here. The equations are laws of the substitution
    defined by recursion on the terms, which the σ-calculus of Abadi,
    Cardelli, Curien and Lévy (Explicit Substitutions, JFP 1991, the
    authors' version of 31 May 1991) states of its explicit
    substitutions: composition is its rule Clos, [a[s][t] = a[s ∘ t]]
    (§3.1, p. 11), with a renaming read as a substitution, the identity
    law its rule Id, [a[id] = a], one of the rules its §3.2 adds
    (p. 17), and the laws at a lifted or a single substitution are
    derived equations of the calculus with those added rules
    (pp. 17–18). They are proved pointwise so that no functional
    extensionality axiom is needed, as in `SystemT/Sigma.v`.

    System: SystemF. Layer: syntax.

    License: MIT. *)

From Loquat.SystemF Require Import Syntax.

(** Each law is stated for any function pointwise equal to the
    composite, so that the [TAll] case follows from one lemma about
    lifting. *)

(** * Composition laws *)

Lemma ren_ren_ty A : forall xi zeta rho,
  (forall x, xi (zeta x) = rho x) -> ren_ty xi (ren_ty zeta A) = ren_ty rho A.
Proof.
  induction A; intros xi zeta rho H; simpl; f_equal; auto.
  apply IHA. intros [|n]; simpl; congruence.
Qed.

Lemma subst_ren_ty A : forall s xi s',
  (forall x, s (xi x) = s' x) -> subst_ty s (ren_ty xi A) = subst_ty s' A.
Proof.
  induction A; intros s xi s' H; simpl; [apply H | f_equal ..]; auto.
  apply IHA. intros [|n]; simpl; [reflexivity | now rewrite H].
Qed.

Lemma ren_subst_ty A : forall xi s s',
  (forall x, ren_ty xi (s x) = s' x) ->
  ren_ty xi (subst_ty s A) = subst_ty s' A.
Proof.
  induction A; intros xi s s' H; simpl; [apply H | f_equal ..]; auto.
  apply IHA. intros [|n]; simpl; [reflexivity |].
  rewrite <- H. rewrite !(ren_ren_ty _ _ _ (fun x => S (xi x)));
    reflexivity.
Qed.

Lemma subst_subst_ty A : forall s s0 s',
  (forall x, subst_ty s (s0 x) = s' x) ->
  subst_ty s (subst_ty s0 A) = subst_ty s' A.
Proof.
  induction A; intros s s0 s' H; simpl; [apply H | f_equal ..]; auto.
  apply IHA. intros [|n]; simpl; [reflexivity |].
  rewrite <- H. rewrite (subst_ren_ty _ _ _ (fun x => ren_ty S (s x)))
    by reflexivity.
  symmetry. apply ren_subst_ty. reflexivity.
Qed.

Lemma subst_ty_id A : forall s, (forall x, s x = TVar x) -> subst_ty s A = A.
Proof.
  induction A; intros s H; simpl; [apply H | f_equal ..]; auto.
  apply IHA. intros [|n]; simpl; [reflexivity | now rewrite H].
Qed.

(** A renaming is the substitution of the variables it names. *)
Lemma ren_as_subst_ty A : forall xi,
  ren_ty xi A = subst_ty (fun n => TVar (xi n)) A.
Proof.
  induction A; intros xi; simpl; f_equal; auto.
  rewrite IHA. apply subst_ty_ext. intros [|n]; reflexivity.
Qed.

(** * Equations used by the stability proofs *)

(** Instantiating a shifted type undoes the shift. *)
Lemma subst1_ty_shift A B : subst1_ty B (ren_ty S A) = A.
Proof.
  unfold subst1_ty. rewrite (subst_ren_ty _ _ _ TVar) by reflexivity.
  now apply subst_ty_id.
Qed.

(** Substitution under a binder commutes with the shift. *)
Lemma up_ty_shift s A :
  subst_ty (up_ty s) (ren_ty S A) = ren_ty S (subst_ty s A).
Proof.
  rewrite (subst_ren_ty _ _ _ (fun x => ren_ty S (s x))) by reflexivity.
  symmetry. now apply ren_subst_ty.
Qed.

(** Substitution commutes with instantiation. *)
Lemma subst_ty_subst1 s A B :
  subst_ty s (subst1_ty B A) = subst1_ty (subst_ty s B) (subst_ty (up_ty s) A).
Proof.
  unfold subst1_ty.
  rewrite (subst_subst_ty _ _ _ (scons (subst_ty s B) s))
    by (intros [|n]; reflexivity).
  symmetry. apply subst_subst_ty. intros [|n]; simpl; [reflexivity |].
  apply subst1_ty_shift.
Qed.
