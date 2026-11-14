(** Reducibility of D5's identity types: types that reduce to identity
    types with convertible parts, and the reducible equality of their
    terms, given the term relation of the carrier: reflexivities at
    terms related to both endpoints, and convertible neutrals.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Id.v at commit 9ca549d, its
    IdRedTyPack, IdPropEq and IdRedTmEq, with the reducibility pack of
    the carrier replaced by its term relation, which the logical
    relation's case for identity types takes as an argument, with the
    endpoints and the fact that it is a partial equivalence.
    The file is D3's MLTTUniverses.LogicalRelation.Definition.Id,
    unchanged but for its imports, which give D5's terms and
    judgments.
    The definitions are generic over the terms and come from
    LibLogRel.LogRelIdProp, which this file re-exports; they are named
    here for this system's identity types and reflexivity.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.LibLogRel Require Export LogRelIdProp.

Notation IdRedTy := (LogRelIdProp.IdRedTy (term := term) (Id := tId)).
Notation Build_IdRedTy := (LogRelIdProp.Build_IdRedTy (term := term) (Id := tId)).
Notation IdPropEq := (LogRelIdProp.IdPropEq (term := term) (Id := tId) (Refl := tRefl)).
Notation IdRedTmEq := (LogRelIdProp.IdRedTmEq (term := term) (Id := tId) (Refl := tRefl)).
