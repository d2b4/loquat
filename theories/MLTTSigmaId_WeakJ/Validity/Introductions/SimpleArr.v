(** Validity of non-dependent function types of D2-W, and of
    application and abstraction at them.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/SimpleArr.v at commit 9ca549d.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: LibLogRel.Utils, MLTTSigmaId_WeakJ.Syntax.All,
    MLTTSigmaId_WeakJ.GenericAll, LibLogRel.NotationsLogRel,
    MLTTSigmaId_WeakJ.LogicalRelation,
    MLTTSigmaId_WeakJ.LogicalRelation.Properties,
    MLTTSigmaId_WeakJ.Validity.Validity, MLTTSigmaId_WeakJ.Validity.Induction,
    MLTTSigmaId_WeakJ.Validity.Irrelevance,
    MLTTSigmaId_WeakJ.Validity.IrrelevancePER,
    MLTTSigmaId_WeakJ.Validity.Properties, MLTTSigmaId_WeakJ.Validity.Escape,
    MLTTSigmaId_WeakJ.Validity.Introductions.Pi,
    MLTTSigmaId_WeakJ.Validity.Introductions.Application,
    MLTTSigmaId_WeakJ.Validity.Introductions.Lambda,
    MLTTSigmaId_WeakJ.Validity.Introductions.Var.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll.
From Loquat.MLTTSigmaId_WeakJ Require Import LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Properties.
From Loquat.MLTTSigmaId_WeakJ.Validity Require Import Validity Induction Irrelevance
  IrrelevancePER Properties Escape.
From Loquat.MLTTSigmaId_WeakJ.Validity.Introductions Require Import Pi Application Lambda Var.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section SimpleArrValidity.

  Context `{GenericTypingProperties}.

  Lemma simpleArrValid {l Γ Γ' F F' G G'} (VΓ : [||-v Γ ≅ Γ'])
    (VF : [Γ ||-v< l > F ≅ F' | VΓ ])
    (VG : [Γ ||-v< l > G ≅ G' | VΓ]) :
    [Γ ||-v<l> arr F G ≅ arr F' G' | VΓ].
  Proof.
    unshelve eapply PiValid; tea.
    erewrite <-2!wk1_ren_on.
    now eapply wk1ValidTy.
  Qed.

  Lemma simple_appValid {Γ Γ' t t' u u' F F' G G' l}
    (VΓ : [||-v Γ ≅ Γ'])
    {VF : [Γ ||-v<l> F ≅ F' | VΓ]}
    (VG : [Γ ||-v<l> G ≅ G' | VΓ])
    (VΠ : [Γ ||-v<l> arr F G ≅ arr F' G' | VΓ])
    (Vt : [Γ ||-v<l> t ≅ t' : arr F G | _ | VΠ])
    (Vu : [Γ ||-v<l> u ≅ u' : F | _ | VF]) :
    [Γ ||-v<l> tApp t u ≅ tApp t' u' : G| _ | VG].
  Proof.
    unshelve (eapply irrValidTmRfl;[|now eapply appcongValid]).
    1: now eapply irrValidTmRfl.
    now bsimpl.
  Qed.

End SimpleArrValidity.
