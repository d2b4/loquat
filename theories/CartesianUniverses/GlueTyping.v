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
    published version, §2.11, the rules of Glue types (p. 447). C3's
    lemma that a weakened type at any term is the type is
    IdentitySquare.v's [ty_subst1_shift] here. The proofs but that of
    [glue_inv], which inducts on this row's typing, are
    LibCubical.GlueTyping's, taken at this rung's row of the typing of
    Glue ([RowGlueTyping.v]) by the functor of LibCubical's
    [GlueTypingRow.v].

    System: CartesianUniverses. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.CartesianUniverses Require Export CofStability IdentitySquare.
From Loquat.CartesianUniverses Require RowGlueTyping.
From Loquat.LibCubical Require GlueTypingRow.

Include Loquat.LibCubical.GlueTypingRow.Make (Loquat.CartesianUniverses.RowGlueTyping.R).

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
