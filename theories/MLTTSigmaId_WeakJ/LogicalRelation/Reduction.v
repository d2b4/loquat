(** Closure of the logical relation of D2-W under weak-head
    expansion of types and terms, and its converse for weak-head normal
    forms.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Reduction.v at commit 9ca549d, from redFwd
    to the end; the lemmas before it are in
    MLTTSigmaId_WeakJ.LogicalRelation.ReductionLemmas.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId_WeakJ.Syntax.All, MLTTSigmaId_WeakJ.GenericAll,
    LibLogRel.NotationsLogRel, MLTTSigmaId_WeakJ.LogicalRelation,
    MLTTSigmaId_WeakJ.LogicalRelation.Induction, .Inversion, .Escape, .Irrelevance,
    .Transitivity, .TransitivityConsequences, .ReductionLemmas.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Induction Inversion Escape Irrelevance
  Transitivity TransitivityConsequences.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Export ReductionLemmas.

Set Universe Polymorphism.

Section Reduction.
Context `{GenericTypingProperties}.

Set Printing Primitive Projection Parameters.

Lemma redFwd {Γ l A B} (lr : [Γ ||-<l> A ≅ B]) :
  [Γ ||-<l> (whredtyL lr).(tyred_whnf) ≅ (whredtyR lr).(tyred_whnf)].
Proof.
  indLR lr.
  - intros []; cbn in *; apply LRU_; econstructor; tea; gtyping.
  - intros []; cbn in *; apply LRne_; econstructor.
    1,2: eapply redtywf_refl; gtyping.
    tea.
  - intros [???? [] []] _ _; cbn in *; apply LRPi'; econstructor.
    1,2: econstructor; [eapply redtywf_refl|..]; tea; gtyping.
    all: tea.
  - intros []; cbn in *; apply LRNat_; econstructor; gtyping.
  - intros []; cbn in *; apply LREmpty_; econstructor; gtyping.
  - intros [???? [] []] _ _; cbn in *; apply LRSig'; econstructor.
    1,2: econstructor; [eapply redtywf_refl|..]; tea; gtyping.
    all: tea.
  - intros [] _; cbn in *; apply LRId'; econstructor.
    1,2: eapply redtywf_refl; gtyping.
    all: tea.
Qed.

Lemma redFwd' {Γ l A B} (lr : [Γ ||-<l> A ≅ B]) :
  [Γ ||-<l> A ≅ (whredtyL lr).(tyred_whnf)] × [Γ ||-<l> B ≅ (whredtyR lr).(tyred_whnf)].
Proof.
  split.
  - eapply redSubst; [eapply lrefl, redFwd|]; gtyping.
  - eapply redSubst; [eapply urefl, redFwd|]; gtyping.
Qed.

Arguments IdRedTy.outTy {_ _ _ _ _ _ _ _ _ _ _ _ _ _} _ /.

Lemma redFwdURedTm {Γ l l' A B t} {h : [Γ ||-U<l> A ≅ B]}
  (Rt : URedTm l' Γ t) : URedTm l' Γ (URedTm.te Rt).
Proof.
  destruct Rt; econstructor; cbn; tea.
  eapply redtmwf_refl; gtyping.
Defined.

Lemma redFwdPiRedTm {Γ l A B t} {ΠA : [Γ ||-Π<l> A ≅ B]}
  (Rt : PiRedTm ΠA t) : PiRedTm ΠA (PiRedTmEq.nf Rt).
Proof.
  destruct Rt; econstructor; cbn; tea.
  cbn in *; eapply redtmwf_refl; gtyping.
Defined.

Lemma redFwdSigRedTm {Γ l A B t} {ΣA : [Γ ||-Σ<l> A ≅ B]}
  (Rt : SigRedTm ΣA t) : SigRedTm ΣA (SigRedTmEq.nf Rt).
Proof.
  destruct Rt; econstructor; cbn; tea.
  cbn in *; eapply redtmwf_refl; gtyping.
Defined.

Lemma redTmFwd {Γ l A B t u} {RA : [Γ ||-<l> A ≅ B]}
  (Rtu : [Γ ||-<l> t ≅ u : A | RA]) :
  [Γ ||-<l> (whredtmL Rtu).(tmred_whnf) ≅ (whredtmR Rtu).(tmred_whnf) : _  | RA].
Proof.
  revert Rtu; caseLR RA; intros h []; cbn in *; unshelve econstructor.
  all: try match goal with
    | [|- URedTm _ _ _] => tea ; (unshelve now eapply redFwdURedTm) ; [| | | tea]
    | [|- PiRedTm _ _] => tea ; now eapply redFwdPiRedTm
    | [|- SigRedTm _ _] => tea; now eapply redFwdSigRedTm
    | [|- [_ |-[ _ ] _ :⤳*: _ : _]] => apply redtmwf_refl ; cbn; gtyping end.
  all: tea.
  pose proof (Rtu := redTyRecFwd _ relEq).
  pose proof (eql := whredtm_ty_det (whredtyL Rtu) (whredtm redL)).
  pose proof (eqr := whredtm_ty_det (whredtyR Rtu) (whredtm redR)).
  cbn in eql, eqr; rewrite <-eql, <-eqr.
  eapply redTyRecBwd, redFwd.
Qed.

Lemma redTmFwd' {Γ l A B t u} {RA : [Γ ||-<l> A ≅ B]}
  (Rtu : [Γ ||-<l> t ≅ u : A | RA]) :
  [× [Γ ||-<l> t ≅ (whredtmL Rtu).(tmred_whnf) : _| RA],
    [Γ ||-<l> (whredtmL Rtu).(tmred_whnf) ≅ (whredtmR Rtu).(tmred_whnf) : _  | RA],
    [Γ ||-<l> (whredtmR Rtu).(tmred_whnf) ≅ u : _ | RA],
    [Γ ||-<l> A ≅ (whredtyL RA).(tyred_whnf)] &
    [Γ ||-<l> A ≅ (whredtyR RA).(tyred_whnf)] ].
Proof.
  pose proof (redTmFwd Rtu); pose proof (redFwd' RA) as [RAwh RBwh].
  split; tea.
  + eapply redSubstLeftTmEq; [now eapply lrefl|].
    eapply redtm_conv; [|symmetry; now eapply escapeEq ].
    eapply tmred_whnf_red.
  + symmetry; eapply redSubstLeftTmEq; [now eapply urefl|].
    eapply redtm_conv; [|symmetry; now eapply escapeEq ].
    eapply tmred_whnf_red.
  + etransitivity;[|tea]; tea.
Qed.

End Reduction.
