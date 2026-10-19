(** A tactic that turns renamings by shifts back into well-formed
    weakenings, so that stability under weakening applies. The tactic
    is generic over the terms and comes from LibLogRel.RenToWk since
    2026-10-19; here it is applied to the renaming and the lifting of
    renamings of these terms.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/GenericTyping.v at commit 9ca549d.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: LibLogRel.RenToWk, MLTTSigmaId_WeakJ.Syntax.All.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import RenToWk.

Ltac renToWk := renToWk_with ren_term upRen_term_term.
