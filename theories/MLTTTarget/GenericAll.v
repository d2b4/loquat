(** The generic typing interface of D5 in one import, as LogRel-
    Coq's single file provides it.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/GenericTyping.v at commit 9ca549d. That file is split here
    into the files this one exports.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.GenericTyping, MLTTTarget.GenericTypingProperties,
    MLTTTarget.GenericTypingBundle, MLTTTarget.GenericTypingRenToWk,
    MLTTTarget.GenericConsequences, LibLogRel.SigIdGenericDerived,
    LibLogRel.SigIdGenericComp, LibLogRel.SigIdGenericEta,
    MLTTTarget.GenericDeterminism.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTTarget Require Export GenericTyping GenericTypingProperties
  GenericTypingBundle GenericTypingRenToWk GenericConsequences
  GenericDeterminism.
From Loquat.LibLogRel Require Export SigIdGenericDerived SigIdGenericComp
  SigIdGenericEta.
