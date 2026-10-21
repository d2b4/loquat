(** Examples of the logical relation of the MLTT core at the declarative
    instance: the natural numbers and the empty type are reducible types
    at level zero, and zero is a reducible natural number.

    Source: Written here, following the logical relation of LogRel-Coq
    (Adjedj, Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à
    la Coq, CPP 2024), as adapted in MLTT.LogicalRelation.

    System: MLTT. Layer: semantic metatheory.
    Dependencies: MLTT.Syntax.All, MLTT.GenericAll, MLTT.DeclarativeTyping,
    MLTT.DeclarativeInstances, MLTT.LogicalRelation,
    MLTT.TypingProperties.WeakDeclarativeInstance.

    License: MIT. *)

From Loquat.MLTT.Syntax Require Import All.
From Loquat.MLTT Require Import GenericAll DeclarativeTyping
  DeclarativeInstances LogicalRelation.
From Loquat.MLTT.TypingProperties Require Import WeakDeclarativeInstance.
Import WeakDeclarativeTypingProperties.

Definition lr_nat : [ ε ||-< zero > tNat ].
Proof.
  apply LRNat_; constructor; apply redtywf_refl; exact (wfTypeNat connil).
Defined. (* data: a witness in Type; matches and projections on it reduce *)

Example lr_zero : [ ε ||-< zero > tZero : tNat | lr_nat ].
Proof.
  cbn. econstructor.
  1,2: apply redtmwf_refl; exact (wfTermZero connil).
  - exact (TermRefl (wfTermZero connil)).
  - constructor.
Qed.

Example lr_empty : [ ε ||-< zero > tEmpty ].
Proof.
  apply LREmpty_; constructor; apply redtywf_refl; exact (wfTypeEmpty connil).
Qed.
