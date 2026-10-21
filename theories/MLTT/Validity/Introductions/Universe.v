(** Validity of the universe of the MLTT core, and of the types that
    are valid as terms of the universe.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Universe.v at commit 9ca549d.

    System: MLTT. Layer: semantic metatheory.
    Dependencies: LibLogRel.Utils, MLTT.Syntax.All, MLTT.GenericAll,
    LibLogRel.NotationsLogRel, MLTT.LogicalRelation,
    MLTT.LogicalRelation.Properties,
    MLTT.LogicalRelation.Introductions.Universe, MLTT.Validity.Validity,
    MLTT.Validity.Induction, MLTT.Validity.Irrelevance,
    MLTT.Validity.IrrelevancePER, MLTT.Validity.Properties,
    MLTT.Validity.Escape.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTT.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTT Require Import GenericAll.
From Loquat.MLTT Require Import LogicalRelation.
From Loquat.MLTT.LogicalRelation Require Import Properties.
From Loquat.MLTT.LogicalRelation.Introductions Require Import Universe.
From Loquat.MLTT.Validity Require Import Validity Induction Irrelevance
  IrrelevancePER Properties Escape.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section Universe.
Context `{GenericTypingProperties} {Γ Γ' : context}.

Lemma UValid (VΓ : [||-v Γ ≅ Γ' ]) : [Γ ||-v<one> U | VΓ].
Proof.  unshelve econstructor; intros; now eapply LRU_, redUOneCtx. Defined. (* data: a witness in Type; matches and projections on it reduce *)

Lemma univValid {A A' l} l' {VΓ : [||-v Γ ≅ Γ']}
  {VU : [Γ ||-v<l> U | VΓ]}
  (VA : [Γ ||-v<l> A ≅ A' : U | VΓ | VU]) :
  [Γ ||-v<l'> A ≅ A' | VΓ].
Proof. constructor; intros ???? Vσ ; eapply UnivEq; exact (validTmExt VA _ Vσ). Qed.

End Universe.
