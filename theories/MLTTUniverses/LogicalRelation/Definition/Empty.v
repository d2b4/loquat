(** Reducibility of D3's empty type: types that reduce to [tEmpty], and
    the reducible equality of their terms, which reduce to convertible
    neutrals.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Empty.v at commit 9ca549d, its
    EmptyRedTy and EmptyRedTmEq, here in Prop.
    The definitions are generic over the terms and come from
    LibLogRel.LogRelEmptyProp, which this file re-exports; they are named
    here for this system's empty type.

    System: MLTTUniverses. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTUniverses.Syntax Require Import All.
From Loquat.LibLogRel Require Export LogRelEmptyProp.

Notation EmptyRedTy := (LogRelEmptyProp.EmptyRedTy (term := term) (Empty := tEmpty)).
Notation EmptyRedTmEq := (LogRelEmptyProp.EmptyRedTmEq (term := term) (Empty := tEmpty)).
