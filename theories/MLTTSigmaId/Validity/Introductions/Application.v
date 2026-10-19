(** Validity of application in D2, and of its congruence.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Application.v at commit 9ca549d.

    System: MLTTSigmaId. Layer: semantic metatheory.
    Dependencies: LibLogRel.Utils, MLTTSigmaId.Syntax.All,
    MLTTSigmaId.GenericAll, LibLogRel.NotationsLogRel,
    MLTTSigmaId.LogicalRelation, MLTTSigmaId.LogicalRelation.Properties,
    MLTTSigmaId.LogicalRelation.Introductions.Application,
    MLTTSigmaId.Validity.Validity, MLTTSigmaId.Validity.Induction,
    MLTTSigmaId.Validity.Irrelevance, MLTTSigmaId.Validity.IrrelevancePER,
    MLTTSigmaId.Validity.Properties, MLTTSigmaId.Validity.Escape,
    MLTTSigmaId.Validity.Introductions.Pi,
    MLTTSigmaId.Validity.ValidityTactics.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTSigmaId.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId Require Import GenericAll.
From Loquat.MLTTSigmaId Require Import LogicalRelation.
From Loquat.MLTTSigmaId.LogicalRelation Require Import Properties.
From Loquat.MLTTSigmaId.LogicalRelation.Introductions Require Import Application.
From Loquat.MLTTSigmaId.Validity Require Import Validity Induction Irrelevance
  IrrelevancePER Properties Escape.
From Loquat.MLTTSigmaId.Validity.Introductions Require Import Pi.
From Loquat.MLTTSigmaId.Validity Require Import ValidityTactics.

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
