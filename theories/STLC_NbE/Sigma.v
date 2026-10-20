(** Composition laws of renaming and substitution for the variant
    normalized by evaluation: the σ-calculus equations that stability of
    conversion needs beyond those of `STLC/Sigma.v`.

    Source: Written here, as in `STLC/Sigma.v`. The equations are those
    of the σ-calculus (Abadi, Cardelli, Curien and Lévy, Explicit
    Substitutions, JFP 1991), proved pointwise so that no functional
    extensionality axiom is needed.

    System: STLC_NbE. Layer: syntax.
    Dependencies: STLC.Syntax, STLC.Sigma.

    License: MIT. *)

From Loquat.STLC Require Import Syntax Sigma.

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
