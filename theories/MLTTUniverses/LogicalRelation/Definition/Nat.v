(** Reducibility of D3's natural numbers: types that reduce to [tNat],
    and the reducible equality of their terms, which reduce to zero, to
    successors of related terms, or to convertible neutrals.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Nat.v at commit 9ca549d, its
    NatRedTy, NatRedTmEq and NatPropEq, here in Prop.
    The definitions are generic over the terms and come from
    LibLogRel.LogRelNatProp, which this file re-exports; they are named
    here for this system's natural numbers.

    System: MLTTUniverses. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTUniverses.Syntax Require Import All.
From Loquat.LibLogRel Require Export LogRelNatProp.

Notation NatRedTy := (LogRelNatProp.NatRedTy (term := term) (Nat := tNat)).
Notation NatRedTmEq :=
  (LogRelNatProp.NatRedTmEq (term := term) (Nat := tNat) (Zero := tZero) (Succ := tSucc)).
Notation NatPropEq :=
  (LogRelNatProp.NatPropEq (term := term) (Nat := tNat) (Zero := tZero) (Succ := tSucc)).
