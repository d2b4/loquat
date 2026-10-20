(** Irrelevance for the logical relation of D2-W: two witnesses
    that a type is reducible, at any levels, relate the same terms; and
    reducibility is cumulative in the universe levels of Rocq.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Irrelevance.v at commit 9ca549d. Its
    sections IrrΣ and IrrId are in
    MLTTSigmaId_WeakJ.LogicalRelation.IrrelevanceSigId. The lemmas are
    generic over the terms and come from LibLogRel.LogRelIrrelevance,
    which this file re-exports; irrLR and cumLR, headline theorems, are
    restated here and proved by the library's.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId_WeakJ.Syntax.All, MLTTSigmaId_WeakJ.GenericAll,
    LibLogRel.NotationsLogRel, MLTTSigmaId_WeakJ.LogicalRelation,
    MLTTSigmaId_WeakJ.LogicalRelation.Inversion, .IrrelevanceSigId,
    LibLogRel.LogRelIrrelevance, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Inversion IrrelevanceSigId.
From Loquat.LibLogRel Require Export LogRelIrrelevance.

Set Universe Polymorphism.

(** We show a general version of irrelevance, saying that the relation associated to
  two witnesses of reducibility of A (Γ ||-<l1> A ≅ B1 and Γ ||-<l2> A ≅ B2) coincide. *)
(** Interestingly, we also show irrelevance with respect to universe levels, which is crucial
in later parts of the development, where this avoids creating spurious constraints on universe levels.*)

(** The lemmas are generic over the terms and come from
    LibLogRel.LogRelIrrelevance, which this file re-exports; irrLR and
    cumLR, headline theorems, are stated here for this system's logical
    relation. *)

Theorem irrLR@{i j k l i' j' k' l' v} `{GenericTypingProperties} {l1 l2}
  {Γ A B1 B2} (R1 : [Γ ||-<l1> A ≅ B1]) (R2 : [Γ ||-<l2> A ≅ B2]) :
    irr@{v i j k l i' j' k' l'} R1 R2.
Proof. exact (LogRelIrrelevance.irrLR R1 R2). Qed.

Theorem cumLR@{i j k l i' j' k' l'} `{GenericTypingProperties} {lA}
  {Γ A B} (lr : [ LogRel@{i j k l} lA | Γ ||- A ≅ B ]) :
  [ LogRel@{i' j' k' l'} lA | Γ ||- A ≅ B ].
Proof. exact (LogRelIrrelevance.cumLR lr). Qed.
