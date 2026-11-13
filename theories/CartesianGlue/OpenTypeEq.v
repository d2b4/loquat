(** The clause of C2's fundamental lemma of open terms for an equality
    of types, for binders, Π and Σ types: computability at every
    instance and computable substitution ([ofund_ty]) passes along a
    binder's type to an equal one, and between two Π or two Σ types
    whose parts are equal and pass it.

    In C1c the computability of a type passes to any type equal to it,
    by induction on their sizes through the inversion of type equality
    (C1c's OpenTypeConv.v). In C2 this needs the fundamental lemma: a
    Glue type on a cofibration that holds equals its partial type, but
    is computable only if its base is, and an arbitrary well-formed
    base is computable only by the fundamental lemma. So the
    fundamental lemma carries the equivalence of the two sides'
    computability along the derivation of an equality, rule by rule,
    and this file proves its cases for Π and Σ types.

    Source: Written here, beside Huber, Canonicity for Cubical Type
    Theory, arXiv 1607.04156v2, Theorem 4.3 (Soundness, p. 17), whose
    [Γ ⊨ A = B] is proved with the other judgments by induction on the
    derivation (p. 28), as here, and C1c's OpenFundamental.v, whose
    cases of the formation of Π and Σ types these follow. The proofs are LibCubical's, taken at this rung's row
    of the formation and equality of Π and Σ types ([RowOpenTypeEq.v])
    by the functor of LibCubical's [OpenTypeEqRow.v].
    Theorem 4.3's [Γ ⊨ J] (Definition 4.1, p. 16) relates the images
    under two substitutions forced equal; the clauses here are unary,
    at one computable substitution.

    System: CartesianGlue. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.CartesianGlue Require Export OpenInstances OpenConversion Presupposition.
From Loquat.CartesianGlue Require RowOpenTypeEq.
From Loquat.LibCubical Require OpenTypeEqRow.
Import ListNotations.

Include Loquat.LibCubical.OpenTypeEqRow.Make (Loquat.CartesianGlue.RowOpenTypeEq.R).

(** * Examples *)

(** [bool] is computable in any context, and so is [bool → bool]. *)
Example ofund_ty_bool_arrow : ofund_ty [] [] (TPi TBool TBool).
Proof.
  assert (Hb : forall Gamma, ofund_ty [] Gamma TBool)
    by (intros Gamma rho tau Delta _ Hos; exact (ocompty_bool_wf _ (proj1 Hos))).
  assert (HB : wf_ty [] [] TBool) by apply W_bool, C_nil.
  apply ofund_ty_pi;
    [exact HB | apply W_bool, C_cons; [apply C_nil | exact HB] | apply Hb | apply Hb].
Qed.
