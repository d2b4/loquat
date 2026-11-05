(** Reducibility of the empty type of D2-W, and of its
    eliminator applied to reducible arguments.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Introductions/Empty.v at commit 9ca549d. The
    lemmas are generic over the terms and come from
    LibLogRel.LogRelIntroEmpty, which this file re-exports;
    emptyElimRedEq, a headline theorem, is restated here and proved by
    the library's.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId_WeakJ.Syntax.All, MLTTSigmaId_WeakJ.GenericAll,
    LibLogRel.NotationsLogRel, MLTTSigmaId_WeakJ.LogicalRelation,
    MLTTSigmaId_WeakJ.LogicalRelation.Properties, LibLogRel.LogRelIntroEmpty.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Properties.
From Loquat.LibLogRel Require Export LogRelIntroEmpty.

Set Universe Polymorphism.

(** The lemmas are generic over the terms and come from
    LibLogRel.LogRelIntroEmpty, which this file re-exports;
    emptyElimRedEq, a headline theorem, is stated here for this system's
    logical relation. *)

Section EmptyElimRedEq.
  Context `{GenericTypingProperties} {Γ l P Q}
    (wfΓ : [|- Γ])
    (NN : [Γ ||-Empty tEmpty ≅ tEmpty])
    (RN := LREmpty_ _ NN)
    (WtP : [Γ,, tEmpty |- P])
    (WtQ : [Γ,, tEmpty |- Q])
    (eqPQ : [Γ,, tEmpty |- P ≅ Q])
    (RPQext : forall n n', [Γ ||-<l> n ≅ n' : _ | RN] -> [Γ ||-<l> P[n..] ≅ Q[n'..]]).

  Theorem emptyElimRedEq n n' (Rnn' : [Γ ||-<l> n ≅ n' : _ | RN]) :
    [Γ ||-<l> tEmptyElim P n ≅ tEmptyElim Q n' : _ | RPQext _ _ Rnn' ].
  Proof. now eapply LogRelIntroEmpty.emptyElimRedEq. Qed.
End EmptyElimRedEq.
