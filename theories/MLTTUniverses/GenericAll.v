(** The generic typing interface of D3 in one import, as LogRel-
    Coq's single file provides it.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/GenericTyping.v at commit 9ca549d. That file is split here
    into the files this one exports.

    System: MLTTUniverses. Layer: semantic metatheory.
    Dependencies: MLTTUniverses.GenericTyping, MLTTUniverses.GenericTypingProperties,
    MLTTUniverses.GenericTypingBundle, MLTTUniverses.GenericTypingRenToWk,
    MLTTUniverses.GenericConsequences, LibLogRel.SigIdGenericDerived,
    LibLogRel.SigIdGenericComp, LibLogRel.SigIdGenericEta,
    MLTTUniverses.GenericDeterminism.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTUniverses Require Export GenericTyping GenericTypingProperties
  GenericTypingBundle GenericTypingRenToWk GenericConsequences
  GenericDeterminism.
From Loquat.LibLogRel Require Export SigIdGenericDerived SigIdGenericComp
  SigIdGenericEta.
