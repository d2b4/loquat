(** Composition laws of renaming and substitution for NumFuzz: the
    σ-calculus equations that its substitution lemma and its
    normalization proof need.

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
    extensionality axiom is needed, as in `Fuzz/Sigma.v`.

    System: NumFuzz. Layer: syntax.

    License: MIT. *)

From Loquat.NumFuzz Require Import Syntax.

Section Sigma.

Context {R Ops : Type}.
Local Notation tm := (tm R Ops).
Implicit Types (t v w : tm) (sigma tau theta : nat -> tm).

(** Each law is stated for any function pointwise equal to the
    composite, so that the binders of NumFuzz's terms follow from
    one lemma about lifting. *)

(** * Renaming after renaming *)

Lemma ren_ren_ext t : forall xi zeta rho,
  (forall x, xi (zeta x) = rho x) -> ren xi (ren zeta t) = ren rho t.
Proof.
  induction t; intros xi zeta rho H; simpl; f_equal; eauto using up_ren_ren.
Qed.

Lemma ren_ren t xi zeta :
  ren xi (ren zeta t) = ren (fun x => xi (zeta x)) t.
Proof. now apply ren_ren_ext. Qed.

(** * Substitution after renaming *)

Lemma up_subst_ren sigma xi tau :
  (forall x, sigma (xi x) = tau x) ->
  forall x, up sigma (up_ren xi x) = up tau x.
Proof. intros H [|n]; simpl; [reflexivity | now rewrite H]. Qed.

Lemma subst_ren_ext t : forall sigma xi tau,
  (forall x, sigma (xi x) = tau x) -> subst sigma (ren xi t) = subst tau t.
Proof.
  induction t; intros sigma xi tau H; simpl; [apply H | f_equal ..];
    eauto using up_subst_ren.
Qed.

Lemma subst_ren t sigma xi :
  subst sigma (ren xi t) = subst (fun x => sigma (xi x)) t.
Proof. now apply subst_ren_ext. Qed.

(** * Renaming after substitution *)

Lemma up_ren_subst xi sigma tau :
  (forall x, ren xi (sigma x) = tau x) ->
  forall x, ren (up_ren xi) (up sigma x) = up tau x.
Proof.
  intros H [|n]; simpl; [reflexivity |].
  rewrite <- H, !ren_ren. reflexivity.
Qed.

Lemma ren_subst_ext t : forall xi sigma tau,
  (forall x, ren xi (sigma x) = tau x) -> ren xi (subst sigma t) = subst tau t.
Proof.
  induction t; intros xi sigma tau H; simpl; [apply H | f_equal ..];
    eauto using up_ren_subst.
Qed.

(** * Substitution after substitution *)

Lemma up_subst_subst tau sigma theta :
  (forall x, subst tau (sigma x) = theta x) ->
  forall x, subst (up tau) (up sigma x) = up theta x.
Proof.
  intros H [|n]; simpl; [reflexivity |].
  rewrite <- H, subst_ren. symmetry. apply ren_subst_ext. reflexivity.
Qed.

Lemma subst_subst_ext t : forall tau sigma theta,
  (forall x, subst tau (sigma x) = theta x) ->
  subst tau (subst sigma t) = subst theta t.
Proof.
  induction t; intros tau sigma theta H; simpl; [apply H | f_equal ..];
    eauto using up_subst_subst.
Qed.

(** * Instantiating the bound variable after a lifted substitution *)

(** Substituting [v] for the bound variable after a lifted substitution
    [up sigma] is substituting with [scons v sigma], provided each
    [sigma x] is unchanged by substitution, as closed terms are. *)
Lemma subst1_up v sigma t :
  (forall x tau, subst tau (sigma x) = sigma x) ->
  subst1 v (subst (up sigma) t) = subst (scons v sigma) t.
Proof.
  intros Hclosed. unfold subst1. apply subst_subst_ext.
  intros [|n]; simpl; [reflexivity |].
  rewrite subst_ren. apply Hclosed.
Qed.

(** Likewise for the two variables bound by [letpair]. *)
Lemma subst2_up v w sigma t :
  (forall x tau, subst tau (sigma x) = sigma x) ->
  subst2 v w (subst (up (up sigma)) t) = subst (scons w (scons v sigma)) t.
Proof.
  intros Hclosed. unfold subst2. apply subst_subst_ext.
  intros [|[|n]]; simpl; [reflexivity | reflexivity |].
  rewrite !subst_ren. apply Hclosed.
Qed.

(** * Identity *)

Lemma up_id sigma :
  (forall x, sigma x = var x) -> forall x, up sigma x = var x.
Proof. intros H [|n]; simpl; [reflexivity | now rewrite H]. Qed.

Lemma subst_id_ext t : forall sigma,
  (forall x, sigma x = var x) -> subst sigma t = t.
Proof.
  induction t; intros sigma H; simpl; [apply H | f_equal ..];
    eauto using up_id.
Qed.

End Sigma.
