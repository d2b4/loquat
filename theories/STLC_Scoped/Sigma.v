(** Composition laws of renaming and substitution for the scope-indexed
    simply typed λ-calculus: the σ-calculus equations the normalization
    proof needs.

    Source: Written here, following `STLC/Sigma.v`. The equations are
    laws of the substitution defined by recursion on the terms, which
    the σ-calculus of Abadi, Cardelli, Curien and Lévy (Explicit
    Substitutions, JFP 1991, the authors' version of 31 May 1991) states
    of its explicit substitutions: composition is its rule Clos,
    [a[s][t] = a[s ∘ t]] (§3.1, p. 11), with a renaming read as a
    substitution, the identity law its rule Id, [a[id] = a], one of the
    rules its §3.2 adds (p. 17), and the laws at a lifted or a single
    substitution are derived equations of the calculus with those added
    rules (pp. 17–18). They are proved pointwise so that no functional
    extensionality axiom is needed.

    System: STLC_Scoped. Layer: syntax.

    License: MIT. *)

From Loquat.STLC_Scoped Require Import Syntax.

(** * Renaming after renaming *)

Lemma ren_ren {k} (t : tm k) : forall m n (xi : fin m -> fin n) zeta,
  ren xi (ren zeta t) = ren (fun x => xi (zeta x)) t.
Proof.
  induction t; intros m' n' xi zeta; simpl; f_equal; auto.
  rewrite IHt. apply ren_ext. intros [x |]; reflexivity.
Qed.

(** * Substitution after renaming *)

Lemma subst_ren {k} (t : tm k) : forall m n (sigma : fin m -> tm n) xi,
  subst sigma (ren xi t) = subst (fun x => sigma (xi x)) t.
Proof.
  induction t; intros m' n' sigma xi; simpl; f_equal; auto.
  rewrite IHt. apply subst_ext. intros [x |]; reflexivity.
Qed.

(** * Renaming after substitution *)

Lemma ren_subst {k} (t : tm k) : forall m n (xi : fin m -> fin n) sigma,
  ren xi (subst sigma t) = subst (fun x => ren xi (sigma x)) t.
Proof.
  induction t; intros m' n' xi sigma; simpl; f_equal; auto.
  rewrite IHt. apply subst_ext. intros [x |]; simpl; [| reflexivity].
  rewrite !ren_ren. apply ren_ext. reflexivity.
Qed.

(** * Substitution after substitution *)

Lemma subst_subst {k} (t : tm k) : forall m n (tau : fin m -> tm n) sigma,
  subst tau (subst sigma t) = subst (fun x => subst tau (sigma x)) t.
Proof.
  induction t; intros m' n' tau sigma; simpl; f_equal; auto.
  rewrite IHt. apply subst_ext. intros [x |]; simpl; [| reflexivity].
  rewrite subst_ren, ren_subst. apply subst_ext. reflexivity.
Qed.

(** * Identity *)

Lemma subst_var {n} (t : tm n) : forall (sigma : fin n -> tm n),
  (forall x, sigma x = var x) -> subst sigma t = t.
Proof.
  induction t; intros sigma H; simpl; f_equal; auto.
  apply IHt. intros [x |]; simpl; [now rewrite H | reflexivity].
Qed.

Corollary subst_id {n} (t : tm n) : subst var t = t.
Proof. now apply subst_var. Qed.

(** * Instantiating the bound variable after a lifted substitution *)

(** Substituting [v] for the bound variable after a lifted closing
    substitution [up sigma] is substituting with [scons v sigma]. The
    terms of [sigma] are closed by their type, so unlike
    `STLC/Sigma.v` the lemma needs no closedness hypothesis. *)
Lemma subst1_up {m} (v : tm 0) (sigma : fin m -> tm 0) (t : tm (S m)) :
  subst1 v (subst (up sigma) t) = subst (scons v sigma) t.
Proof.
  unfold subst1. rewrite subst_subst.
  apply subst_ext. intros [x |]; simpl; [| reflexivity].
  rewrite subst_ren. apply subst_id.
Qed.
