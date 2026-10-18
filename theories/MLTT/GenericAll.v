(** The generic typing interface of the MLTT core in one import, as LogRel-
    Coq's single file provides it.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/GenericTyping.v at commit 9ca549d. That file is split here
    into the files this one exports.

    System: MLTT. Layer: semantic metatheory.
    Dependencies: MLTT.GenericTyping, MLTT.GenericTypingProperties,
    MLTT.GenericTypingBundle, MLTT.GenericTypingRenToWk,
    MLTT.GenericConsequences, MLTT.GenericDerived,
    MLTT.GenericDerivedComp, MLTT.GenericDeterminism.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTT Require Export GenericTyping GenericTypingProperties
  GenericTypingBundle GenericTypingRenToWk GenericConsequences
  GenericDerived GenericDerivedComp GenericDeterminism.
