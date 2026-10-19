(** Reflection for the logical relation of D2-W: well-typed
    neutral terms related by neutral conversion are reducibly equal at
    every reducible type, and in particular so is the last variable.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Neutral.v at commit 9ca549d, from
    reflect_Nat to the end; the lemmas before it are in
    MLTTSigmaId_WeakJ.LogicalRelation.NeutralLemmas.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId_WeakJ.Syntax.All, MLTTSigmaId_WeakJ.GenericAll,
    LibLogRel.NotationsLogRel, MLTTSigmaId_WeakJ.LogicalRelation,
    MLTTSigmaId_WeakJ.LogicalRelation.Induction, .Inversion, .Escape, .Irrelevance,
    .Symmetry, .Transitivity, .TransitivityConsequences, .NeutralLemmas,
    Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Induction Inversion Escape Irrelevance
  Symmetry Transitivity TransitivityConsequences.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Export NeutralLemmas.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section Neutral.
Context `{GenericTypingProperties}.

Lemma reflect_Nat {l Γ A B} (NA : [Γ ||-Nat A ≅ B]) : reflect (LRNat_ l NA).
Proof.
  red; intros; pose proof (whredL_conv (LRNat_ l NA)).
  assert [Γ |- n : tNat] by now eapply ty_conv.
  econstructor.
  1,2: eapply redtmwf_refl; tea; now eapply ty_conv.
  2: do 2 constructor; tea.
  1: eapply convtm_convneu ; [now constructor|..].
  1,3: eapply convneu_conv; [|eassumption]; tea.
  eapply ty_conv; eassumption.
Qed.

Lemma reflect_Empty {l Γ A B} (NA : [Γ ||-Empty A ≅ B]) : reflect (LREmpty_ l NA).
Proof.
  red; intros; pose proof (whredL_conv (LREmpty_ l NA)).
  assert [Γ |- n : tEmpty] by now eapply ty_conv.
  assert [Γ |- n' : tEmpty] by now eapply ty_conv.
  econstructor.
  1,2: eapply redtmwf_refl; tea; now eapply ty_conv.
  constructor; tea; now eapply convneu_conv.
Qed.

Lemma reflect_Id {l Γ A B} (IA : [Γ ||-Id<l> A ≅ B]) :
  reflect (LRId' IA).
Proof.
  red; intros; pose proof (whredL_conv (LRId' IA)).
  assert [Γ |- n : IdRedTy.outTy IA] by now eapply ty_conv.
  assert [Γ |- n' : IdRedTy.outTy IA] by now eapply ty_conv.
  econstructor.
  1,2: eapply redtmwf_refl; tea; now eapply ty_conv.
  2: do 2 constructor; tea.
  1: eapply convtm_convneu ; [now constructor|..].
  all: now eapply convneu_conv.
Qed.

Lemma reflectLR {l Γ A B} (RA : [Γ ||-<l> A ≅ B]) : reflect RA.
Proof.
  indLR RA; intros.
  - now apply reflect_U.
  - now apply reflect_ne.
  - now apply reflect_Pi.
  - now apply reflect_Nat.
  - now apply reflect_Empty.
  - now apply reflect_Sig.
  - now apply reflect_Id.
Qed.

Definition neuTerm {l Γ A B} (RA : [Γ ||-<l> A ≅ B]) {n} :=
  reflect_diag RA (reflectLR RA) n.

Lemma neNfTermEq {Γ l A n n'} (RA : [Γ ||-<l> A]) : [Γ ||-NeNf n ≅ n' : A] -> [RA | Γ ||- n ≅ n' : A].
Proof. intros []; now eapply reflectLR. Qed.


Lemma var0conv {l Γ A A' B'} (RA : [Γ ,, A ||-<l> A' ≅ B']) :
  [Γ,, A |- A⟨↑⟩ ≅ A'] ->
  [Γ |- A] ->
  [Γ ,, A ||-<l> tRel 0 : A' | RA].
Proof.
  apply reflect_var0 ; now eapply reflectLR.
Qed.

Lemma var0 {l Γ A A' B'} (RA : [Γ ,, A ||-<l> A' ≅ B']) :
  A⟨↑⟩ = A' ->
  [Γ |- A] ->
  [Γ ,, A ||-<l> tRel 0 : A' | RA].
Proof.
  intros; subst; apply var0conv; tea.
  eapply lrefl; now escape.
Qed.

End Neutral.


