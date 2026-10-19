(** Contexts of D2-W as lists of types. The relation that gives a de
    Bruijn index its type, weakened to the context, is generic over the
    terms and comes from LibLogRel.Syntax.ContextAccess, which this file
    re-exports.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Syntax/Context.v at commit 9ca549d, up to in_ctx.

    System: MLTTSigmaId_WeakJ. Layer: syntax.
    Dependencies: LibLogRel.Syntax.ContextAccess, LibLogRel.Utils,
    LibLogRel.Syntax.BasicAst, MLTTSigmaId_WeakJ.AutoSubst.Extra,
    Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import ssreflect Morphisms Setoid.
From Loquat.LibLogRel Require Import Utils.
From Loquat.LibLogRel.Syntax Require Import BasicAst.
From Loquat.MLTTSigmaId_WeakJ.AutoSubst Require Import Extra.
From Loquat.LibLogRel.Syntax Require Export ContextAccess.

Set Primitive Projections.

(** ** Context declaration *)
(** Context: list of declarations *)
(** Terms use de Bruijn indices to refer to context entries.*)

Definition context := list term.

Notation "'ε'" := (@nil term).
Notation " Γ ,, d " := (@cons term d Γ) (at level 20, d at next level).
Notation " Γ ,,, Δ " := (@app term Δ Γ) (at level 25, Δ at next level, left associativity).
