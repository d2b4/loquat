(** Composition laws of renaming and substitution on System F terms, of
    both sorts, and the laws that relate type substitution to term
    substitution.

    Source: Written here. The equations are laws of the substitution
    defined by recursion on the terms for a syntax with two sorts of
    variable, which the σ-calculus of Abadi, Cardelli, Curien and Lévy
    (Explicit Substitutions, JFP 1991, the authors' version of 31 May
    1991) states of its explicit substitutions: composition is its rule
    Clos, [a[s][t] = a[s ∘ t]] (§3.1, p. 11), with a renaming read as a
    substitution, the identity law its rule Id, [a[id] = a], one of the
    rules its §3.2 adds (p. 17), and the laws at a lifted or a single
    substitution are derived equations of the calculus with those added
    rules (pp. 17–18). They are proved pointwise so that no functional
    extensionality axiom is needed, as in `SystemF/TypeSigma.v`.

    System: SystemF. Layer: syntax.

    License: MIT. *)

From Loquat.SystemF Require Import Syntax TypeSigma.

(** * Type substitution in terms *)

Lemma subst_tm_ty_comp t : forall s s0 s',
  (forall x, subst_ty s (s0 x) = s' x) ->
  subst_tm_ty s (subst_tm_ty s0 t) = subst_tm_ty s' t.
Proof.
  induction t; intros s s0 s' H; simpl; f_equal;
    auto using subst_subst_ty.
  apply IHt. intros [|n]; simpl; [reflexivity |].
  rewrite up_ty_shift. now rewrite H.
Qed.

Lemma subst_tm_ty_id t : forall s,
  (forall x, s x = TVar x) -> subst_tm_ty s t = t.
Proof.
  induction t; intros s H; simpl; f_equal; auto using subst_ty_id.
  apply IHt. intros [|n]; simpl; [reflexivity | now rewrite H].
Qed.

(** Instantiating a shifted term undoes the shift. *)
Corollary subst1_shift_tm_ty B t : subst1_tm_ty B (shift_tm_ty t) = t.
Proof.
  unfold subst1_tm_ty, shift_tm_ty.
  rewrite (subst_tm_ty_comp _ _ _ TVar) by reflexivity.
  now apply subst_tm_ty_id.
Qed.

(** Instantiating a type abstraction's body after a lifted type
    substitution. *)
Corollary subst1_up_tm_ty B s t :
  subst1_tm_ty B (subst_tm_ty (up_ty s) t) = subst_tm_ty (scons B s) t.
Proof.
  apply subst_tm_ty_comp. intros [|n]; simpl; [reflexivity |].
  apply subst1_ty_shift.
Qed.

(** * Term renaming and type substitution commute *)

Lemma ren_subst_tm_ty t : forall xi s,
  ren xi (subst_tm_ty s t) = subst_tm_ty s (ren xi t).
Proof. induction t; intros xi s; simpl; f_equal; auto. Qed.

(** * Type substitution distributes over term substitution *)

Lemma subst_tm_ty_subst t : forall s sigma,
  subst_tm_ty s (subst sigma t) =
  subst (fun x => subst_tm_ty s (sigma x)) (subst_tm_ty s t).
Proof.
  induction t; intros s sigma; simpl; f_equal; auto.
  - rewrite IHt. apply subst_ext. intros [|n]; simpl; [reflexivity |].
    symmetry. apply ren_subst_tm_ty.
  - rewrite IHt. apply subst_ext. intros n. unfold up_tm, shift_tm_ty.
    rewrite !(subst_tm_ty_comp _ _ _ (fun n => ren_ty S (s n))).
    + reflexivity.
    + intros m. symmetry. apply ren_as_subst_ty.
    + reflexivity.
Qed.

(** * Term substitution *)

Lemma ren_ren t : forall xi zeta rho,
  (forall x, xi (zeta x) = rho x) -> ren xi (ren zeta t) = ren rho t.
Proof.
  induction t; intros xi zeta rho H; simpl; f_equal; auto.
  apply IHt. intros [|n]; simpl; congruence.
Qed.

Lemma subst_ren t : forall sigma xi tau,
  (forall x, sigma (xi x) = tau x) -> subst sigma (ren xi t) = subst tau t.
Proof.
  induction t; intros sigma xi tau H; simpl; [apply H | f_equal ..]; auto.
  - apply IHt. intros [|n]; simpl; [reflexivity | now rewrite H].
  - apply IHt. intros n. unfold up_tm. now rewrite H.
Qed.

Lemma ren_subst t : forall xi sigma tau,
  (forall x, ren xi (sigma x) = tau x) -> ren xi (subst sigma t) = subst tau t.
Proof.
  induction t; intros xi sigma tau H; simpl; [apply H | f_equal ..]; auto.
  - apply IHt. intros [|n]; simpl; [reflexivity |].
    rewrite <- H. rewrite !(ren_ren _ _ _ (fun x => S (xi x))); reflexivity.
  - apply IHt. intros n. unfold up_tm, shift_tm_ty.
    rewrite <- H. apply ren_subst_tm_ty.
Qed.

Lemma subst_subst t : forall tau sigma theta,
  (forall x, subst tau (sigma x) = theta x) ->
  subst tau (subst sigma t) = subst theta t.
Proof.
  induction t; intros tau sigma theta H; simpl; [apply H | f_equal ..];
    auto.
  - apply IHt. intros [|n]; simpl; [reflexivity |].
    rewrite <- H. rewrite (subst_ren _ _ _ (fun x => ren S (tau x)))
      by reflexivity.
    symmetry. apply ren_subst. reflexivity.
  - apply IHt. intros n. unfold up_tm, shift_tm_ty.
    rewrite <- H. rewrite subst_tm_ty_subst. reflexivity.
Qed.

Lemma subst_id t : forall sigma,
  (forall x, sigma x = var x) -> subst sigma t = t.
Proof.
  induction t; intros sigma H; simpl; [apply H | f_equal ..]; auto.
  - apply IHt. intros [|n]; simpl; [reflexivity | now rewrite H].
  - apply IHt. intros n. unfold up_tm, shift_tm_ty. now rewrite H.
Qed.
