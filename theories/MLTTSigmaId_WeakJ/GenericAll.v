(** The generic typing interface of D2-W in one import, as LogRel-
    Coq's single file provides it.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/GenericTyping.v at commit 9ca549d. That file is split here
    into the files this one exports.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId_WeakJ.GenericTyping, MLTTSigmaId_WeakJ.GenericTypingProperties,
    MLTTSigmaId_WeakJ.GenericTypingBundle, MLTTSigmaId_WeakJ.GenericTypingRenToWk,
    LibLogRel.GenericProperties, LibLogRel.SigIdGenericConsequences,
    LibLogRel.SigIdGenericDerived,
    LibLogRel.SigIdGenericComp, LibLogRel.SigIdGenericEta,
    MLTTSigmaId_WeakJ.GenericDeterminism.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId_WeakJ Require Export GenericTyping GenericTypingProperties
  GenericTypingBundle GenericTypingRenToWk GenericDeterminism.
From Loquat.LibLogRel Require Export GenericProperties SigIdGenericConsequences.
From Loquat.LibLogRel Require Export SigIdGenericDerived SigIdGenericComp
  SigIdGenericEta.
