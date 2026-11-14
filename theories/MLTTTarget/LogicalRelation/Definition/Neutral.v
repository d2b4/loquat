(** Reducibility of D5's neutral types: types that reduce to decodings
    of neutral codes, and the reducible equality of their terms, which
    reduce to neutrals convertible as neutrals.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Ne.v at commit 9ca549d, its
    neRedTy and neRedTmEq, with a neutral type the decoding of a neutral
    code that is not a lift, each code neutral at some universe, and the
    decodings convertible. The codes' universes may differ, so their
    neutral conversion at one universe would not compose.
    The file is D3's MLTTUniverses.LogicalRelation.Definition.Neutral,
    unchanged but for its imports, which give D5's terms and
    judgments.
    The definitions are generic over the terms and come from
    LibLogRel.LogRelNeutralProp, which this file re-exports; they are
    named here for this system's decoding, lifts and universes.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.LibLogRel Require Export LogRelNeutralProp.

Notation neRedTy :=
  (LogRelNeutralProp.neRedTy (term := term) (El := tEl) (isLift := isLift) (U := tSort)).
Notation neRedTmEq := (LogRelNeutralProp.neRedTmEq (term := term)).
Notation neRedTy_ty :=
  (LogRelNeutralProp.neRedTy_ty (term := term) (El := tEl) (isLift := isLift) (U := tSort)).
