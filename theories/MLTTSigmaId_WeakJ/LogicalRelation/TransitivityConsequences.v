(** Consequences of symmetry and transitivity for the logical relation of
    D2-W: reducibility of types and of terms are partial
    equivalence relations, and the irrelevance lemmas they give.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Transitivity.v at commit 9ca549d, from
    perLRTy to the end.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: LibLogRel.PackedPER, MLTTSigmaId_WeakJ.Syntax.All,
    MLTTSigmaId_WeakJ.GenericAll, LibLogRel.NotationsLogRel,
    MLTTSigmaId_WeakJ.LogicalRelation,
    MLTTSigmaId_WeakJ.LogicalRelation.Induction, .Escape, .Irrelevance,
    .Symmetry, .TransitivityLemmas, .Transitivity, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import PackedPER.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Induction Escape Irrelevance Symmetry
  TransitivityLemmas Transitivity.

Set Universe Polymorphism.

Instance perLRTy `{GenericTypingProperties} {Γ l} : PER (LRAdequate Γ (LogRel l)).
Proof.
  constructor.
  - intros A B RAB; exact (symLR RAB).(symRed).
  - intros A B C RAB RBC; exact (transLR RAB RBC).(transRed).
Defined.

Section Consequences.
Context `{GenericTypingProperties}.

Lemma lreflRedTm  {Γ l A B} {RAB : [Γ ||-<l> A ≅ B]} {t u} : [Γ ||-<l> t ≅ u : _ | RAB] -> [Γ ||-<l> t ≅ t : _ | RAB].
Proof. intros Rtu; eapply irrLR, (transLR RAB _).(transRedTm); tea; now eapply (symLR _).(symRedTm). Qed.

Lemma ureflRedTm  {Γ l A B} {RAB : [Γ ||-<l> A ≅ B]} {t u} : [Γ ||-<l> t ≅ u : _ | RAB] -> [Γ ||-<l> u ≅ u : _ | RAB].
Proof. intros Rtu%((symLR _).(symRedTm)); eapply (symLR _).(symRedTm); now eapply lreflRedTm. Qed.

Lemma symRedTm' {Γ l A B} {RAB : [Γ ||-<l> A ≅ B]} {t u} : [Γ ||-<l> t ≅ u : _ | RAB] -> [Γ ||-<l> u ≅ t : _ | RAB].
Proof.
  intros Rtu. eapply irrLR, (transLR RAB _).(transRedTm).
  2: now eapply (symLR _).(symRedTm).
  now eapply ureflRedTm.
Qed.

Lemma irrLRConv {Γ l A A' B B'} (RAB : [Γ ||-<l> A ≅ B]) (RA : [Γ ||-<l> A ≅ A']) (RB : [Γ ||-<l> B ≅ B']) {t u} :
  [Γ ||-<l> t ≅ u : _ | RA ] -> [Γ ||-<l> t ≅ u : _ | RB ].
Proof.
  intros Rtu%(irrLR _ RAB)%((symLR _).(symRedTm))%symRedTm'; now eapply irrLR.
Qed.

Lemma irrLRCum@{i j k l i' j' k' l' i0 j0 k0 l0} {Γ l0 l l' A A' B B'}
  (RAB : [LogRel@{i0 j0 k0 l0} l0 | Γ ||- A ≅ B])
  (RA : [LogRel@{i j k l} l | Γ ||- A ≅ A'])
  (RB : [LogRel@{i' j' k' l'} l' | Γ ||- B ≅ B']) {t u} :
  [Γ ||-<l> t ≅ u : _ | RA ] -> [Γ ||-<l'> t ≅ u : _ | RB ].
Proof.
  intros Rtu%(irrLR _ RAB)%((symLR _).(symRedTm))%symRedTm'; now eapply irrLR.
Qed.

Lemma irrLRSym {Γ l A B} (RAB : [Γ ||-<l> A ≅ B]) (RBA : [Γ ||-<l> B ≅ A]) {t u} :
  [Γ ||-<l> t ≅ u : _ | RAB] -> [Γ ||-<l> t ≅ u : _ | RBA].
Proof. intros; now eapply irrLRConv. Qed.

Lemma irrLREq {Γ l A A' B B'} (RAB : [Γ ||-<l> A ≅ B]) (RAB' : [Γ ||-<l> A' ≅ B']) (eqA : A = A') {t u}
  : [Γ ||-<l> t ≅ u : _ | RAB] -> [Γ ||-<l> t ≅ u : _ | RAB'].
Proof. eapply irrLRConv; subst; now eapply lrefl. Qed.

Lemma irrLREqCum@{i j k l i' j' k' l'} {Γ l l' A A' B B'}
  (RAB : [LogRel@{i j k l} l | Γ ||- A ≅ B])
  (RAB' : [LogRel@{i' j' k' l'} l' | Γ ||- A' ≅ B'])
   (eqA : A = A') {t u}
  : [Γ ||-<l> t ≅ u : _ | RAB] -> [Γ ||-<l'> t ≅ u : _ | RAB'].
Proof. eapply irrLRCum; subst; now eapply lrefl. Qed.

End Consequences.

Instance perLRTm `{GenericTypingProperties} {Γ l A B} (RAB : [Γ ||-<l> A ≅ B]) :
  PER (RAB.(LRPack.eqTm)).
Proof.
  constructor.
  - intros ?? Rtu; now eapply symRedTm'.
  - intros ??? Rtu Ruv; eapply irrLR, (transLR _ _).(transRedTm); tea.
    now eapply irrLRConv.
    Unshelve. 2: now symmetry.
Qed.

Instance iperLRTm `{GenericTypingProperties} {Γ l} :
  IPER (LRAdequate Γ (LogRel l)) (fun _ => term) (fun _ _ RA => RA.(LRPack.eqTm)).
Proof.
  constructor.
  - intros; now eapply symLR.
  - intros; now eapply transLR.
Qed.

Lemma kripkeLRlrefl `{GenericTypingProperties} {Γ l A A' B B'}
  {hA : forall Δ (ρ : Δ ≤ Γ) (wfΔ : [|-Δ]), [Δ ||-<l> A⟨ρ⟩ ≅ A'⟨ρ⟩]}
  (hB : forall Δ a b (ρ : Δ ≤ Γ) (wfΔ : [|-Δ])
    (hab : [hA Δ ρ wfΔ | Δ ||- a ≅ b : _]),
    [Δ ||-<l> B[a .: ρ >> tRel] ≅ B'[b .: ρ >> tRel]])
  [Δ a b] (ρ : Δ ≤ Γ) (wfΔ : [|-Δ]) (hab : [hA Δ ρ wfΔ | Δ ||- a ≅ b : _]) :
  [Δ ||-<l> B[a .: ρ >> tRel] ≅ B[b .: ρ >> tRel]].
Proof.
  etransitivity; [eauto|].
  symmetry; now eapply hB, urefl.
Qed.

Lemma kripkeLRurefl `{GenericTypingProperties} {Γ l A A' B B'}
  {hA : forall Δ (ρ : Δ ≤ Γ) (wfΔ : [|-Δ]), [Δ ||-<l> A⟨ρ⟩ ≅ A'⟨ρ⟩]}
  (hB : forall Δ a b (ρ : Δ ≤ Γ) (wfΔ : [|-Δ])
    (hab : [hA Δ ρ wfΔ | Δ ||- a ≅ b : _]),
    [Δ ||-<l> B[a .: ρ >> tRel] ≅ B'[b .: ρ >> tRel]])
  [Δ a b] (ρ : Δ ≤ Γ) (wfΔ : [|-Δ]) (hab : [hA Δ ρ wfΔ | Δ ||- a ≅ b : _]) :
  [Δ ||-<l> B'[a .: ρ >> tRel] ≅ B'[b .: ρ >> tRel]].
Proof.
  eapply kripkeLRlrefl; tea; intros; symmetry; eapply hB; now symmetry.
Qed.