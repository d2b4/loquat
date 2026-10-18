(** Examples of the generic judgments of the MLTT core at the declarative
    instance, well-typed substitutions, context conversion and reduction
    to weak-head normal form, and of stability under weakening.

    Source: Written here, following the generic interface of LogRel-Coq
    (Adjedj, Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à
    la Coq, CPP 2024), as adapted in MLTT.GenericTyping.

    System: MLTT. Layer: syntactic metatheory.
    Dependencies: MLTT.Syntax.All, MLTT.GenericTyping,
    MLTT.DeclarativeTyping, MLTT.DeclarativeInstances, MLTT.Examples,
    MLTT.TypingProperties.DeclarativeProperties,
    MLTT.TypingProperties.WeakDeclarativeInstance, Stdlib.

    License: MIT. *)

From Stdlib Require Import ssreflect.
From Loquat.MLTT.Syntax Require Import All.
From Loquat.MLTT Require Import GenericTyping DeclarativeTyping
  DeclarativeInstances Examples.
From Loquat.MLTT.TypingProperties Require Import DeclarativeProperties
  WeakDeclarativeInstance.
Import DeclarativeTypingData.

(** Substituting zero for the one variable of [ε ,, ℕ] is a well-typed
    substitution from the empty context. *)
Example subst_zero : [ ε |-[ de ]s tZero .. : ε ,, tNat ].
Proof.
  apply well_scons.
  - apply well_sempty.
  - exact (wfTermZero connil).
Qed.

Example ctx_conv : [ |-[ de ] ε ,, tNat ≅ ε ,, tNat ].
Proof.
  apply conv_ccons; [apply conv_cempty | exact (TypeRefl (wfTypeNat connil))].
Qed.

(** [ℕ] is already a weak-head normal type. *)
Example nat_whnf : [ ε |-[ de ] tNat ↘ ].
Proof.
  exists tNat.
  - split; [exact (wfTypeNat connil)|].
    split; [exact (wfTypeNat connil) | apply redIdAlg
      | exact (TypeRefl (wfTypeNat connil))].
  - constructor.
Qed.

(** The identity function stays typed after weakening by a variable of
    the empty type. *)
Example ty_id_nat_wk :
  [ ε ,, tEmpty |-[ de ] (tLambda tNat (tRel 0))⟨@wk1 ε tEmpty⟩
      : (arr tNat tNat)⟨@wk1 ε tEmpty⟩ ].
Proof.
  apply typing_wk; [exact ty_id_nat | exact (concons connil (wfTypeEmpty connil))].
Qed.
