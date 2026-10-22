(** Tools for the presupposition of C4's rules of Glue
    (Presupposition.v): the typing of the function of an equivalence
    at an argument, and its congruence; a Glue type is equal to the Glue type on any equivalent
    cofibration; and the partial element of a [glue] is typed at the
    partial type of any Glue type equal to its type. The last is all
    that is inverted of a [glue]: where its cofibration holds, every
    Glue type on it is its partial type, so a conversion relates
    neither the equivalences nor the bases.

    Source: Written here, following C3's GlueTyping.v (CartesianCircle),
    whose statements and proofs hold unchanged over C4's judgments, and
    through it C2's GlueTyping.v (CartesianGlue), itself written for the
    rules of Glue types of Angiuli, Brunerie, Coquand, Harper, Hou
    (Favonia) and Licata, Syntax and models of Cartesian cubical type
    theory, Mathematical Structures in Computer Science 31, 2021,
    published version, §2.11 (pp. 447–449). C3's lemma that a weakened
    type at any term is the type is IdentitySquare.v's
    [ty_subst1_shift] here.

    System: CartesianUniverses. Layer: syntactic metatheory.
    Dependencies: CartesianUniverses.CofStability,
    CartesianUniverses.IdentitySquare, CartesianUniverses.Inversion,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianUniverses Require Export CofStability IdentitySquare.
From Loquat.CartesianUniverses Require Import Inversion.
Import ListNotations.

(** * The function of an equivalence *)

Lemma has_ty_equiv_app phi Gamma T B f g :
  has_ty phi Gamma f (equiv T B) -> has_ty phi Gamma g T ->
  has_ty phi Gamma (app (equiv_fun f) g) B.
Proof.
  intros Hf Hg; pose proof (T_app _ _ _ _ _ _ (T_fst _ _ _ _ _ Hf) Hg) as H.
  now rewrite ty_subst1_shift in H.
Qed.

Lemma tm_eq_equiv_app phi Gamma T B f g g' :
  has_ty phi Gamma f (equiv T B) -> tm_eq phi Gamma g g' T ->
  tm_eq phi Gamma (app (equiv_fun f) g) (app (equiv_fun f) g') B.
Proof.
  intros Hf Hg; pose proof (E_app _ _ _ _ _ _ _ _ (Typing.E_refl _ _ _ _ (T_fst _ _ _ _ _ Hf)) Hg) as H.
  now rewrite ty_subst1_shift in H.
Qed.

(** * Glue *)

(** A Glue type is a Glue type on any equivalent cofibration. *)
Lemma glue_cof_conv phi Gamma a a' T f B :
  wf_ty phi Gamma (TGlue a T f B) -> entails (a :: phi) a' -> entails (a' :: phi) a ->
  wf_ty phi Gamma (TGlue a' T f B) /\ ty_eq phi Gamma (TGlue a' T f B) (TGlue a T f B).
Proof.
  intros Hw Ha Ha'; destruct (wf_glue_inv _ _ _ _ _ _ Hw) as (HB & HT & Hf).
  assert (Hle : cof_le (a' :: phi) (a :: phi)) by exact (cof_le_swap _ _ _ Ha').
  assert (Hw' : wf_ty phi Gamma (TGlue a' T f B)).
  { apply W_glue; [exact HB | exact (proj1 (proj2 judg_cof_le) _ _ _ HT _ Hle)
      | exact (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Hf _ Hle)]. }
  split; [exact Hw' |]; apply TE_glue; [exact Hw' | exact Ha' | exact Ha | | | now apply TE_refl].
  - apply TE_refl; exact (proj1 (proj2 judg_cof_le) _ _ _ HT _ Hle).
  - apply Typing.E_refl; exact (proj1 (proj2 (proj2 judg_cof_le)) _ _ _ _ Hf _ Hle).
Qed.

(** The partial element of a [glue] is typed at the partial type of a
    Glue type equal to its type. *)
Lemma glue_inv phi Gamma a t u X :
  has_ty phi Gamma (glue a t u) X -> exists T f B,
    wf_ty phi Gamma (TGlue a T f B) /\ has_ty (a :: phi) Gamma t T /\
    ty_eq phi Gamma (TGlue a T f B) X.
Proof.
  intros H; remember (glue a t u) as w eqn:E; induction H; inversion E; subst.
  - exists T, f, B; repeat split; [assumption | assumption | now apply TE_refl].
  - destruct (IHhas_ty eq_refl) as (T & f & B' & Hw & Ht & HE).
    exists T, f, B'; repeat split; [exact Hw | exact Ht | exact (TE_trans _ _ _ _ _ HE H0)].
Qed.
