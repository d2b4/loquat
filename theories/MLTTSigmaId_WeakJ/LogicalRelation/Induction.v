(** Induction principles for the logical relation of D2-W, and
    embedding between levels.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Induction.v at commit 9ca549d.
    The principles and the tactics indLR and caseLR are generic over
    the terms and come from LibLogRel.LogRelInduction, which this file
    re-exports.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId_WeakJ.LogicalRelation, LibLogRel.LogRelInduction.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId_WeakJ Require Import LogicalRelation.
From Loquat.LibLogRel Require Export LogRelInduction.
