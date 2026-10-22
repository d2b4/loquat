(** The relation that gives a de Bruijn index its type in a context,
    weakened to the context, generic over the terms: a context is a list
    of terms, and the systems built from LogRel-Coq instantiate the
    terms and their renaming with their own. The notations of the empty
    context, of extension by one declaration and of concatenation are
    generic too, and the systems' Syntax/Context.v re-export them.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Syntax/Context.v at commit 9ca549d, its notations of
    contexts and from in_ctx on. Moved here from the copies of
    Syntax/Context.v in MLTT, MLTTSigmaId, MLTTSigmaId_WeakJ,
    MLTTUniverses and MLTTTarget, with the terms and their renaming made
    section variables and the notations left to infer the terms.

    System: LibLogRel. Layer: syntax.
    Dependencies: LibLogRel.AutoSubst.core, LibLogRel.AutoSubst.unscoped.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
Import UnscopedNotations.

Set Primitive Projections.

(** ** Notations of contexts *)

Notation "'ε'" := (@nil _).
Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).
Notation " Γ ,,, Δ " := (@app _ Δ Γ) (at level 25, Δ at next level, left associativity).

Section ContextAccess.

Context {term : Set} `{Ren1 (nat -> nat) term term}.

(** States that a definition, correctly weakened, is in a context. *)
Inductive in_ctx : list term -> nat -> term -> Type :=
  | in_here (Γ : list term) d : in_ctx (cons d Γ) 0 (d⟨↑⟩)
  | in_there (Γ : list term) d d' n :
    in_ctx Γ n d -> in_ctx (cons d' Γ) (S n) (d⟨↑⟩).

Lemma in_ctx_inj Γ n decl decl' :
  in_ctx Γ n decl -> in_ctx Γ n decl' -> decl = decl'.
Proof.
  induction 1 in decl' |- * ; inversion 1 ; subst.
  1: reflexivity.
  f_equal; eauto.
Qed.

End ContextAccess.
