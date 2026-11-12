(** Composition laws of renaming and substitution for the simply typed
    λ-calculus: the σ-calculus equations the normalization proof needs.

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
    extensionality axiom is needed.

    System: STLC. Layer: syntax.

    License: MIT. *)

From Loquat.STLC Require Import Syntax.

(** * Renaming after renaming *)

Lemma ren_ren t : forall xi zeta,
  ren xi (ren zeta t) = ren (fun x => xi (zeta x)) t.
Proof.
  induction t; intros xi zeta; simpl; f_equal; auto.
  rewrite IHt. apply ren_ext. intros [|n]; reflexivity.
Qed.

(** * Substitution after renaming *)

Lemma subst_ren t : forall sigma xi,
  subst sigma (ren xi t) = subst (fun x => sigma (xi x)) t.
Proof.
  induction t; intros sigma xi; simpl; f_equal; auto.
  rewrite IHt. apply subst_ext. intros [|n]; reflexivity.
Qed.

(** * Renaming after substitution *)

Lemma ren_subst t : forall xi sigma,
  ren xi (subst sigma t) = subst (fun x => ren xi (sigma x)) t.
Proof.
  induction t; intros xi sigma; simpl; f_equal; auto.
  rewrite IHt. apply subst_ext. intros [|n]; simpl; [reflexivity |].
  rewrite !ren_ren. apply ren_ext. reflexivity.
Qed.

(** * Substitution after substitution *)

Lemma subst_subst t : forall tau sigma,
  subst tau (subst sigma t) = subst (fun x => subst tau (sigma x)) t.
Proof.
  induction t; intros tau sigma; simpl; f_equal; auto.
  rewrite IHt. apply subst_ext. intros [|n]; simpl; [reflexivity |].
  rewrite subst_ren, ren_subst. apply subst_ext. reflexivity.
Qed.

(** * Identity *)

Lemma subst_var t : forall sigma,
  (forall x, sigma x = var x) -> subst sigma t = t.
Proof.
  induction t; intros sigma H; simpl; f_equal; auto.
  apply IHt. intros [|n]; simpl; [reflexivity | now rewrite H].
Qed.

Corollary subst_id t : subst var t = t.
Proof. now apply subst_var. Qed.

(** * Instantiating the bound variable after a lifted substitution *)

(** Substituting [v] for the bound variable after a lifted substitution
    [up sigma] is substituting with [scons v sigma], provided each
    [sigma x] is unchanged by substitution, as closed terms are. *)
Lemma subst1_up v sigma t :
  (forall x tau, subst tau (sigma x) = sigma x) ->
  subst1 v (subst (up sigma) t) = subst (scons v sigma) t.
Proof.
  intros Hclosed. unfold subst1. rewrite subst_subst.
  apply subst_ext. intros [|n]; simpl; [reflexivity |].
  rewrite subst_ren. apply Hclosed.
Qed.
