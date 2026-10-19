(** Validity of a type former with one parameter and one family, such
    as Π, from valid domain and codomain.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Poly.v at commit 9ca549d.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: LibLogRel.Utils, MLTTSigmaId_WeakJ.Syntax.All,
    MLTTSigmaId_WeakJ.GenericAll, LibLogRel.NotationsLogRel,
    MLTTSigmaId_WeakJ.LogicalRelation,
    MLTTSigmaId_WeakJ.LogicalRelation.Properties,
    MLTTSigmaId_WeakJ.LogicalRelation.Introductions.Poly,
    MLTTSigmaId_WeakJ.Validity.Validity, MLTTSigmaId_WeakJ.Validity.Induction,
    MLTTSigmaId_WeakJ.Validity.Irrelevance,
    MLTTSigmaId_WeakJ.Validity.IrrelevancePER,
    MLTTSigmaId_WeakJ.Validity.Properties, MLTTSigmaId_WeakJ.Validity.Escape,
    MLTTSigmaId_WeakJ.Validity.Introductions.Universe, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import ssrbool.
From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll.
From Loquat.MLTTSigmaId_WeakJ Require Import LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Properties.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Introductions Require Import Poly.
From Loquat.MLTTSigmaId_WeakJ.Validity Require Import Validity Induction Irrelevance
  IrrelevancePER Properties Escape.
From Loquat.MLTTSigmaId_WeakJ.Validity.Introductions Require Import Universe.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Lemma eq_subst_1 F G Δ σ : G[up_term_term σ] = G[tRel 0 .: σ⟨ @wk1 Δ F[σ] ⟩].
Proof.
  now bsimpl.
Qed.

Lemma eq_subst_2 G a ρ σ : G[up_term_term σ][a .: ρ >> tRel] = G[a .: σ⟨ρ⟩].
Proof.
  bsimpl ; now substify.
Qed.

Section PolyValidity.

  Context `{GenericTypingProperties}.

  Context {l Γ Γ' F F' G G'} (VΓ : [||-v Γ ≅ Γ'])
    (VF : [Γ ||-v< l > F ≅ F' | VΓ ])
    (VG : [Γ ,, F ||-v< l > G ≅ G' | validSnoc VΓ VF]).

  Context {Δ σ σ'} (wfΔ : [ |-[ ta ] Δ]) (Vσ : [VΓ | Δ ||-v σ ≅ σ' : _ | wfΔ]).

  Lemma substPolyRed : PolyRed Δ l F[σ] F'[σ'] G[up_term_term σ] G'[up_term_term σ'].
  Proof.
    opector.
    - intros; eapply wkLR; tea; now eapply validTyExt.
    - intros. rewrite 2!eq_subst_2.
      now unshelve now eapply validTyExt; tea; eapply consWkSubstEq.
  Qed.

  Lemma substParamRedTy {T}
    (wtyT : forall Γ A B, [Γ |- A] -> [Γ,, A |- B] -> [Γ |- T A B])
    (convT : forall Γ A A' B B', [Γ |- A] -> [Γ |- A ≅ A'] -> [Γ,, A |- B ≅ B'] -> [Γ |- T A B ≅ T A' B']) :
    ParamRedTy T Δ l (T F[σ] G[up_term_term σ]) (T F'[σ'] G'[up_term_term σ']).
  Proof. apply mkParamRedTy; tea; apply substPolyRed. Qed.

End PolyValidity.
