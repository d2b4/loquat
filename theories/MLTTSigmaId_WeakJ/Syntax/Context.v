(** Contexts of D2-W as lists of types. The relation that gives a de
    Bruijn index its type, weakened to the context, is generic over the
    terms and comes from LibLogRel.Syntax.ContextAccess, which this file
    re-exports with the notations of contexts. What
    stays here, the type of contexts, names this system's terms, so each
    system keeps its own copy of this file.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Syntax/Context.v at commit 9ca549d, its type of contexts.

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

(** ** Context declaration *)
(** Context: list of declarations *)
(** Terms use de Bruijn indices to refer to context entries.*)

Notation context := (list term).
