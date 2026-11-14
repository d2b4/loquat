(** Reducibility of the terms of D5's dependent sums, given the term
    relations of the first component and of each instance of the type
    of the second: pairs and neutrals whose projections are related.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Sig.v at commit 9ca549d, its
    isLRPair, SigRedTm and SigRedTmEq, with the reducibility packs
    replaced by the families of term relations of Pi.v; the relation of
    the second projections is indexed by the first projections rather
    than by the proof that they are related.
    The file is D3's MLTTUniverses.LogicalRelation.Definition.Sig,
    unchanged but for its imports, which give D5's terms and
    judgments.
    The definitions are generic over the terms and come from
    LibLogRel.LogRelSigProp, which this file re-exports; they are named
    here for this system's pairs and projections.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.LibLogRel Require Export LogRelSigProp.

Notation isLRPair := (LogRelSigProp.isLRPairProp (term := term) (Pair := tPair)).
Notation SigRedTmEq :=
  (LogRelSigProp.SigRedTmEq (term := term) (Pair := tPair) (Fst := tFst) (Snd := tSnd)).
