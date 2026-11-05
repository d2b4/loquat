(** Reducibility of the codomain of a Π type at a reducible argument,
    and of applications of reducible functions to reducible arguments.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Introductions/Application.v at commit
    9ca549d. The lemmas are generic over the terms and come from
    LibLogRel.LogRelIntroApplication, which this file re-exports;
    appcongTerm, a headline theorem, is restated here and proved by the
    library's. The refolding of substitution is added by redefining the
    refolding step instead of with the Smpl plugin.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId_WeakJ.Syntax.All, MLTTSigmaId_WeakJ.GenericAll,
    LibLogRel.NotationsLogRel, MLTTSigmaId_WeakJ.LogicalRelation,
    MLTTSigmaId_WeakJ.LogicalRelation.Properties,
    LibLogRel.LogRelIntroApplication.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Properties.
From Loquat.LibLogRel Require Export LogRelIntroApplication.

Set Universe Polymorphism.

Ltac fold_subst_term := fold subst_term in *.

Ltac refold_step ::= first
  [ progress change_well_wk | progress fold_wk_ren
  | progress change_autosubst | progress fold_autosubst
  | progress fold_subst_term ].

(** The lemmas are generic over the terms and come from
    LibLogRel.LogRelIntroApplication, which this file re-exports;
    appcongTerm, a headline theorem, is stated here for this system's
    logical relation. *)

Theorem appcongTerm `{GenericTypingProperties} {Γ t t' u u' F F' G G' l l'}
  (RΠ : [Γ ||-<l> tProd F G ≅ tProd F' G'])
  {RF : [Γ ||-<l'> F ≅ F']}
  (Rtt' : [Γ ||-<l> t ≅ t' : tProd F G | RΠ])
  (Ruu' : [Γ ||-<l'> u ≅ u' : F | RF ])
  (RGu : [Γ ||-<l'> G[u..] ≅ G'[u'..]]) :
    [Γ ||-<l'> tApp t u ≅ tApp t' u' : G[u..] | RGu].
Proof. exact (LogRelIntroApplication.appcongTerm RΠ Rtt' Ruu' RGu). Qed.
