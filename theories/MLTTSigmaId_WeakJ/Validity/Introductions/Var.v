(** Validity of variables in D2-W.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Var.v at commit 9ca549d.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: LibLogRel.Utils, MLTTSigmaId_WeakJ.Syntax.All,
    MLTTSigmaId_WeakJ.GenericAll, LibLogRel.NotationsLogRel,
    MLTTSigmaId_WeakJ.LogicalRelation,
    MLTTSigmaId_WeakJ.LogicalRelation.Properties,
    MLTTSigmaId_WeakJ.LogicalRelation.Introductions.Universe,
    MLTTSigmaId_WeakJ.Validity.Validity, MLTTSigmaId_WeakJ.Validity.Induction,
    MLTTSigmaId_WeakJ.Validity.Irrelevance,
    MLTTSigmaId_WeakJ.Validity.IrrelevancePER,
    MLTTSigmaId_WeakJ.Validity.Properties, MLTTSigmaId_WeakJ.Validity.Escape.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll.
From Loquat.MLTTSigmaId_WeakJ Require Import LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Properties.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Introductions Require Import Universe.
From Loquat.MLTTSigmaId_WeakJ.Validity Require Import Validity Induction Irrelevance
  IrrelevancePER Properties Escape.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section Var.
  Context `{GenericTypingProperties}.

  Lemma var0Valid {Γ Γ' l A A'} (VΓ : [||-v Γ ≅ Γ']) (VA : [Γ ||-v<l> A ≅ A'| VΓ]) :
    [Γ,, A ||-v<l> tRel 0 : _ | validSnoc VΓ VA | wk1ValidTy _ VA ].
  Proof.
    constructor; intros; cbn; epose (eqHead Vσσ').
    eapply irrLREq; tea; now bsimpl.
  Qed.

  Lemma var0Valid' {Γ Γ' l A A'} (VΓ : [||-v Γ,,A ≅ Γ']) (VA : [Γ,,A ||-v<l> A⟨↑⟩ ≅ A' | VΓ]) :
    [Γ,, A ||-v<l> tRel 0 : _ | VΓ | VA ].
  Proof.
    pose proof (invValidity VΓ) as (?&?&?&?&?&?&h) ; subst; cbn in h; subst.
    constructor; intros; cbn; eapply irrLREqCum;[| exact (eqHead Vσσ')].
    now asimpl.
  Qed.

  Lemma in_ctx_valid {Γ A n} (hin : in_ctx Γ n A)
    : forall {Γ'} (VΓ : [||-v Γ ≅ Γ']), ∑ l B, [Γ ||-v<l> A ≅ B | VΓ].
  Proof.
    induction hin as [| ???? hin ih] ; intros ? VΓ;
    pose proof (invValidity VΓ) as (?&?&?&VΓ'&VA &?&?); subst; cbn in *; subst.
    2: destruct (ih _ VΓ') as (?&?&?).
    all: eexists _, _; erewrite <- wk1_ren_on; now eapply wk1ValidTy.
  Qed.

  Lemma varnValid {Γ A n} (hin : in_ctx Γ n A) :  forall l {Γ' A'} (VΓ : [||-v Γ ≅ Γ']) (VA : [Γ ||-v<l> A ≅ A' | VΓ]),
    [Γ ||-v<l> tRel n : _ | VΓ | VA ].
  Proof.
    induction hin as [| ???? hin ih]; intros l ?? VΓ VA.
    1: eapply var0Valid'.
    pose proof (invValidity VΓ) as  (?&?&?&VΓ'&VA'&?&h) ; subst; cbn in h; subst.
    destruct (in_ctx_valid hin VΓ') as (?&?&h).
    pose proof (h' := wk1ValidTm VA' _ (ih _ _ _ _ h)).
    cbn -[wk1] in h'; rewrite wk1_ren in h'; unfold shift in h'.
    eapply irrValidTm; tea; change (ren_term ↑ d) with d⟨↑⟩.
    erewrite <- wk1_ren_on; eapply wk1ValidTy.
    eapply irrValidTy; tea; now eapply lrefl.
    Unshelve. 3: now eapply lrefl, convValidTy. now eapply lrefl.
  Qed.

  Lemma var1Valid {Γ l A B} (VΓ : [||-v (Γ,, A) ,, B]) (VA : [_ ||-v<l> A⟨↑⟩⟨↑⟩ | VΓ]) :
    [(Γ,, A) ,, B ||-v<l> tRel 1 : _ | VΓ | VA ].
  Proof.
    eapply varnValid; do 2 constructor.
  Qed.

End Var.
