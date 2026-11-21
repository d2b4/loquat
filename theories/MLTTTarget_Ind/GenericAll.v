(** The generic typing interface of D5-Ind in one import, as D5's
    GenericAll.v gives D5's.

    Source: Adapted from D5's GenericAll.v, itself adapted from
    LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard, Pédrot and Pujet,
    Martin-Löf à la Coq, CPP 2024), file theories/GenericTyping.v at
    commit 9ca549d. That file is split here into the files this one
    exports.

    System: MLTTTarget_Ind. Layer: semantic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTTarget_Ind Require Export GenericTyping GenericTypingProperties
  GenericTypingBundle GenericDeterminism.
From Loquat.LibLogRel Require Export SigIdGenericDerived SigIdGenericEta.
