(** Composition laws of renaming and substitution for the variant
    normalized by evaluation: the σ-calculus equations that stability of
    conversion needs.

    Source: Written here, as in `STLC/Sigma.v`. The equations are those
    of the σ-calculus (Abadi, Cardelli, Curien and Lévy, Explicit
    Substitutions, JFP 1991), proved pointwise so that no functional
    extensionality axiom is needed.

    System: STLC_NbE. Layer: syntax.
    Dependencies: STLC_NbE.Syntax.

    License: MIT. *)

From Loquat.STLC_NbE Require Import Syntax.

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

(** * Commuting with the bound variable *)

(** The β- and η-rules of conversion mention [subst1] and [ren S]; these
    equations move a renaming or a substitution past them. *)

Lemma ren_up_shift xi t : ren (up_ren xi) (ren S t) = ren S (ren xi t).
Proof. rewrite !ren_ren. apply ren_ext. reflexivity. Qed.

Lemma subst_up_shift sigma t : subst (up sigma) (ren S t) = ren S (subst sigma t).
Proof. rewrite subst_ren, ren_subst. apply subst_ext. reflexivity. Qed.

Lemma ren_subst1 xi u t :
  ren xi (subst1 u t) = subst1 (ren xi u) (ren (up_ren xi) t).
Proof.
  unfold subst1. rewrite ren_subst, subst_ren.
  apply subst_ext. intros [|x]; reflexivity.
Qed.

Lemma subst_subst1 sigma u t :
  subst sigma (subst1 u t) = subst1 (subst sigma u) (subst (up sigma) t).
Proof.
  unfold subst1. rewrite !subst_subst.
  apply subst_ext. intros [|x]; simpl; [reflexivity |].
  rewrite subst_ren. symmetry. apply subst_id.
Qed.
