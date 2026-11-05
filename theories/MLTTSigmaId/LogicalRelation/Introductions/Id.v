(** Reducibility of identity types, of refl and of J, with the
    congruences of each.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Introductions/Id.v at commit 9ca549d. The
    lemmas up to reflCongRed are generic over the terms and come from
    LibLogRel.LogRelIntroId, which this file re-exports; reflCongRed, a
    headline theorem, is restated here and proved by the library's.

    System: MLTTSigmaId. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId.Syntax.All, MLTTSigmaId.GenericAll,
    LibLogRel.NotationsLogRel, MLTTSigmaId.LogicalRelation,
    MLTTSigmaId.LogicalRelation.Properties,
    MLTTSigmaId.LogicalRelation.Introductions.Universe,
    LibLogRel.LogRelIntroId.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId Require Import GenericAll LogicalRelation.
From Loquat.MLTTSigmaId.LogicalRelation Require Import Properties.
From Loquat.MLTTSigmaId.LogicalRelation.Introductions Require Import Universe.
From Loquat.LibLogRel Require Export LogRelIntroId.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section IdRed.
  Context `{GenericTypingProperties}.

  (** IdRed0, IdRed, IdCongRedU and reflCongRed0 are generic over the
      terms and come from LibLogRel.LogRelIntroId, which this file
      re-exports; reflCongRed, a headline theorem, is stated here for
      this system's logical relation. *)

Theorem reflCongRed {Γ l A A' x x'}
  (RA : [Γ ||-<l> A ≅ A'])
  (Rxx : [RA | _ ||- x ≅ x' : _])
  (RIA : [Γ ||-<l> tId A x x ≅ tId A' x' x']) :
  [RIA | _ ||- tRefl A x ≅ tRefl A' x' : _].
Proof. now eapply LogRelIntroId.reflCongRed. Qed.

Lemma idElimPropCongRed {Γ l A A' x x' P P' hr hr' y y' e e'}
  (RA : [Γ ||-<l> A ≅ A'])
  (Rxx' : [RA | _ ||- x ≅ x' : _])
  (RIAxx : [Γ ||-<l> tId A x x ≅ tId A' x' x'])
  (RP0 : [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P])
  (RP0' : [Γ ,, A' ,, tId A'⟨@wk1 Γ A'⟩ x'⟨@wk1 Γ A'⟩ (tRel 0) |- P'])
  (RPP0 : [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P ≅ P'])
  (RP : forall {y y' e e'}
    (Ryy' : [RA | _ ||- y ≅ y' : _])
    {RIAxy : [Γ ||-<l> tId A x y ≅ tId A' x' y']}
    (Ree' : [ RIAxy | _ ||- e ≅ e' : _]),
    [Γ ||-<l> P[e .: y..] ≅ P'[e' .: y'..]])
  (Rrfl := (reflCongRed RA Rxx' RIAxx))
  (Rhrhr' : [RP Rxx' Rrfl | _ ||- hr ≅ hr' : _])
  (Ryy' : [RA | _ ||- y ≅ y' : _])
  (RIAxy : [Γ ||-<l> tId A x y ≅ tId A' x' y'])
  (Ree' : [RIAxy | _ ||- e ≅ e' : _])
  (Pee' : IdPropEq (normRedId RIAxy) e e') :
  [RP Ryy' Ree' | _ ||- tIdElim A x P hr y e ≅ tIdElim A' x' P' hr' y' e' : _].
Proof.
  pose proof (RP _ _ _ _ Rxx' _ Rrfl).
  pose proof (RP _ _ _ _ Ryy' _ Ree').
  destruct Pee' as [B B' z z' ?????? xz xz' yz yz'|]; cbn in *; escape.
  - eapply redSubstTmEq; cycle 1.
    + eapply redtm_idElimRefl; tea.
      transitivity z; [|symmetry]; tea.
    + eapply redtm_idElimRefl; tea.
      1-4: eapply ty_conv; tea.
      1: transitivity A; tea; now symmetry.
      2: eapply convtm_conv; [transitivity x; tea; now symmetry|tea].
      eapply convtm_conv; [transitivity y; tea|tea].
      transitivity z; symmetry; tea.
      transitivity x; tea; now symmetry.
    + assert [RA | _ ||- x ≅ y' : _].
      1: transitivity y; tea; transitivity z; [|symmetry]; now eapply irrLR.
      eapply irrLRConv; tea.
      unshelve (etransitivity; [|symmetry]; eapply RP; cycle 3; tea).
      1: now eapply IdRed.
      now eapply reflCongRed0.
  - eapply reflectLR.
    + now eapply ty_IdElim.
    + eapply ty_conv; [|symmetry; tea].
      eapply ty_IdElim; tea.
      all: eapply ty_conv; tea.
    + eapply convneu_IdElim; tea.
      destruct r;  now cbn in *.
Qed.


Lemma idElimCongRed {Γ l A A' x x' P P' hr hr' y y' e e'}
  (RA : [Γ ||-<l> A ≅ A'])
  (Rxx' : [RA | _ ||- x ≅ x' : _])
  (RIAxx : [Γ ||-<l> tId A x x ≅ tId A' x' x'])
  (RP0 : [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P])
  (RP0' : [Γ ,, A' ,, tId A'⟨@wk1 Γ A'⟩ x'⟨@wk1 Γ A'⟩ (tRel 0) |- P'])
  (RPP0 : [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) |- P ≅ P'])
  (RP : forall {y y' e e'}
    (Ryy' : [RA | _ ||- y ≅ y' : _])
    {RIAxy : [Γ ||-<l> tId A x y ≅ tId A' x' y']}
    (Ree' : [ RIAxy | _ ||- e ≅ e' : _]),
    [Γ ||-<l> P[e .: y..] ≅ P'[e' .: y'..]])
  (Rrfl := (reflCongRed RA Rxx' RIAxx))
  (Rhrhr' : [RP Rxx' Rrfl | _ ||- hr ≅ hr' : _])
  (Ryy' : [RA | _ ||- y ≅ y' : _])
  (RIAxy : [Γ ||-<l> tId A x y ≅ tId A' x' y'])
  (Ree' : [RIAxy | _ ||- e ≅ e' : _]) :
  [RP Ryy' Ree' | _ ||- tIdElim A x P hr y e ≅ tIdElim A' x' P' hr' y' e' : _].
Proof.
  assert (nRee' : [LRId' (normRedId RIAxy) | Γ ||- e ≅ e' : _]) by now eapply irrLREq.
  pose proof (redTmFwd' nRee') as [].
  eapply redSubstTmEq.
  + eapply irrLRConv.
    2: unshelve (eapply idElimPropCongRed; cycle 4; [exact (nRee'.(IdRedTmEq.prop))| tea..]); tea.
    2: now eapply irrLR.
    etransitivity; [|symmetry]; eapply RP; cycle 1; [now eapply lrefl| tea..].
  + escape; eapply redtm_idElim; tea; eapply tmr_wf_red; exact (whredtmL nRee').(tmred_whnf_red).
  + escape; eapply redtm_idElim; tea.
    1,3: now eapply ty_conv.
    2: eapply redtm_conv; [eapply tmr_wf_red; exact (whredtmR nRee').(tmred_whnf_red)|].
    2: unfold IdRedTy.outTy; cbn; gtyping.
    eapply ty_conv; tea; eapply escapeEq, RP; tea.
Qed.



End IdRed.