(** Validity of application in D2-W, and of its congruence.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Application.v at commit 9ca549d.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: LibLogRel.Utils, MLTTSigmaId_WeakJ.Syntax.All,
    MLTTSigmaId_WeakJ.GenericAll, LibLogRel.NotationsLogRel,
    MLTTSigmaId_WeakJ.LogicalRelation,
    MLTTSigmaId_WeakJ.LogicalRelation.Properties,
    MLTTSigmaId_WeakJ.LogicalRelation.Introductions.Application,
    MLTTSigmaId_WeakJ.Validity.Validity, MLTTSigmaId_WeakJ.Validity.Induction,
    MLTTSigmaId_WeakJ.Validity.Irrelevance,
    MLTTSigmaId_WeakJ.Validity.IrrelevancePER,
    MLTTSigmaId_WeakJ.Validity.Properties, MLTTSigmaId_WeakJ.Validity.Escape,
    MLTTSigmaId_WeakJ.Validity.Introductions.Pi,
    MLTTSigmaId_WeakJ.Validity.ValidityTactics.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll.
From Loquat.MLTTSigmaId_WeakJ Require Import LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Properties.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Introductions Require Import Application.
From Loquat.MLTTSigmaId_WeakJ.Validity Require Import Validity Induction Irrelevance
  IrrelevancePER Properties Escape.
From Loquat.MLTTSigmaId_WeakJ.Validity.Introductions Require Import Pi.
From Loquat.MLTTSigmaId_WeakJ.Validity Require Import ValidityTactics.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section Application.
Context `{GenericTypingProperties}.

Set Printing Universes.

Lemma appcongValid {Γ Γ' F F' G G' t u a b l}
  {VΓ : [||-v Γ ≅ Γ']}
  {VΠFG : [Γ ||-v<l> tProd F G ≅ tProd F' G' | VΓ]}
  (Vtu : [Γ ||-v<l> t ≅ u : tProd F G | VΓ | VΠFG])
  (Vab : [Γ ||-v<l> a ≅ b : F | VΓ | _])
  (VGa := substSΠ VΠFG Vab) :
  [Γ ||-v<l> tApp t a ≅ tApp u b : G[a..] | VΓ | VGa].
Proof.
  constructor; intros; instValid Vσσ'; cbn.
  unshelve eapply irrLREq; cycle -1.
  1: eapply (appcongTerm RVΠFG RVtu RVab).
  all: refold; now rewrite <-!singleSubstComm'.
Qed.

Lemma appcongValid' {Γ Γ' F F' G G' C C' t u a b l}
  {VΓ : [||-v Γ ≅ Γ']}
  {VΠFG : [Γ ||-v<l> tProd F G ≅ tProd F' G' | VΓ]}
  (Vtu : [Γ ||-v<l> t ≅ u : tProd F G | VΓ | VΠFG])
  (Vab : [Γ ||-v<l> a ≅ b : F | VΓ | validΠdom VΠFG])
  (VC : [Γ ||-v<l> C ≅ C' | VΓ])
  (eqC : C = G[a..]):
  [Γ ||-v<l> tApp t a ≅ tApp u b : C | VΓ | VC].
Proof.
  eapply irrValidTm, appcongValid; tea.
  rewrite <-eqC; irrValid.
  Unshelve. all: irrValid.
Qed.

Lemma appValid {Γ F G t u l}
  {VΓ : [||-v Γ]}
  (* {VF : [Γ ||-v<l> F | VΓ]} *)
  {VΠFG : [Γ ||-v<l> tProd F G | VΓ]}
  (Vt : [Γ ||-v<l> t : tProd F G | VΓ | VΠFG])
  (Vu : [Γ ||-v<l> u : F | VΓ | _])
  (VGu := substSΠ VΠFG Vu) :
  [Γ ||-v<l> tApp t u : G[u..] | VΓ | VGu].
Proof.
  eapply lrefl, appcongValid; tea.
Qed.

End Application.
