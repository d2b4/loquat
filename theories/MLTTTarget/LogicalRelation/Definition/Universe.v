(** Reducibility of D5's universes: a type reducible as the universe
    [U j] below the current level, and the reducible equality of its
    terms, which are codes whose decodings are reducibly convertible at
    level [j] (URedTmEq, UCodeEq). For every [n] the [n]-fold lifts of
    related codes reduce to convertible codes of [U (n + j)], and the
    decodings of their lifts, any number of times on each side, are
    related at level [j]: the decoding of a lifted Π code reduces
    through the lifts of its parts, whose reductions the generic
    interface gives only after subject reduction.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Universe.v at commit 9ca549d,
    its URedTy, URedTm and URedTmEq, with the universe's level a field
    of URedTy, codes in place of types as its terms, and their
    decodings related by the relation of the lower level; and McTT
    (Jang, Gaulin, Hu and Pientka, McTT: A Verified Kernel for a Proof
    Assistant, ICFP 2025), file
    theories/Core/Semantic/PER/Definitions.v at commit 2643df3, whose
    universe case per_univ_elem_core_univ relates two semantic types,
    McTT having no codes, when some relation makes them related at the
    lower level. The lifts of the codes, which
    neither development has, are recorded in the universe case and
    written here.
    The file is D3's MLTTUniverses.LogicalRelation.Definition.Universe,
    unchanged but for its imports, which give D5's terms and
    judgments.
    The definitions are generic over the terms and come from
    LibLogRel.LogRelUniverseProp, which this file re-exports; they are
    named here for this system's universes, codes and decoding.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.LibLogRel Require Export LogRelUniverseProp.

Notation URedTy := (LogRelUniverseProp.URedTy (term := term) (U := tSort)).
Notation URedTm := (LogRelUniverseProp.URedTm (term := term) (U := tSort) (isCode := isCode)).
Notation UCodeEq := (LogRelUniverseProp.UCodeEq (term := term) (U := tSort) (isCode := isCode)).
Notation URedTmEq :=
  (LogRelUniverseProp.URedTmEq (term := term) (U := tSort) (isCode := isCode) (El := tEl)).
Notation URedTmEq_code :=
  (LogRelUniverseProp.URedTmEq_code (term := term) (U := tSort) (isCode := isCode) (El := tEl)).
