(** Closure of the logical relation of D2-W under weak-head expansion of
    types and terms.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Reduction.v at commit 9ca549d, up to
    redwfSubstTmEq; the rest of that file is in
    MLTTSigmaId_WeakJ.LogicalRelation.Reduction.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId_WeakJ.Syntax.All, MLTTSigmaId_WeakJ.GenericAll,
    LibLogRel.NotationsLogRel, MLTTSigmaId_WeakJ.LogicalRelation,
    MLTTSigmaId_WeakJ.LogicalRelation.Induction, .Inversion, .Escape, .Irrelevance,
    .Transitivity, .TransitivityConsequences.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Induction Inversion Escape Irrelevance
  Transitivity TransitivityConsequences.

Set Universe Polymorphism.

Section Reduction.
Context `{GenericTypingProperties}.

Set Printing Primitive Projection Parameters.

Lemma red_redtywf_trans {Γ A B C} : [Γ |- A ⤳* B] -> [Γ |- B :⤳*: C] -> [Γ |- A :⤳*: C].
Proof.
  intros ? []; constructor; tea; now etransitivity.
Qed.

Lemma red_redtmwf_trans {Γ t u v A B} : [Γ |- A ≅ B] -> [Γ |- t ⤳* u : A] -> [Γ |- u :⤳*: v : B] -> [Γ |- t :⤳*: v : B].
Proof.
  intros ?? []; constructor; tea; etransitivity; tea; now eapply redtm_conv.
Qed.

Lemma redSubst {Γ A B B' l} :
  [Γ ||-<l> B ≅ B'] ->
  [Γ |- A ⤳* B] ->
  [Γ ||-<l> A ≅ B'].
Proof.
  intros lr; revert A; indLR lr.
  - intros [] **; apply LRU_.
    econstructor; tea; now eapply red_redtywf_trans.
  - intros [] **; apply LRne_.
    econstructor; tea; now eapply red_redtywf_trans.
  - intros [???? []] **; cbn in *; apply LRPi'.
    econstructor; tea; constructor; tea; now eapply red_redtywf_trans.
  - intros [] **; apply LRNat_.
    constructor; tea; now eapply red_redtywf_trans.
  - intros [] **; apply LREmpty_.
    constructor; tea; now eapply red_redtywf_trans.
  - intros [???? []] **; cbn in *; apply LRSig'.
    econstructor; tea; constructor; tea; now eapply red_redtywf_trans.
  - intros [] **; cbn in *; apply LRId'.
    econstructor; tea; now eapply red_redtywf_trans.
Qed.

Lemma redwfSubst {Γ A B B' l} :
  [Γ ||-<l> B ≅ B'] ->
  [Γ |- A :⤳*: B] ->
  [Γ ||-<l> A ≅ B'].
Proof.
  intros ? []; now eapply redSubst.
Qed.


Lemma redURedTm {Γ l l' A B t u} {h : [Γ ||-U<l> A ≅ B]} :
  [Γ |- t ⤳* u : A] ->
  URedTm l' Γ u ->
  URedTm l' Γ t.
Proof.
  intros redtu ru; pose proof (whredL_conv (LRU_ h)).
  assert [Γ |- t : U] by (eapply ty_conv; [gen_typing| now escape]).
  destruct ru as [nf]; exists nf; tea.
  now eapply red_redtmwf_trans.
Defined.

Lemma redPiRedTm {Γ l A B t u} {h : [Γ ||-Π<l> A ≅ B]} :
  [Γ |- t ⤳* u : A] ->
  PiRedTm h u ->
  PiRedTm h t.
Proof.
  intros redtu ru; pose proof (whredL_conv (LRPi' h)).
  destruct ru as [nf]; exists nf; tea.
  now eapply red_redtmwf_trans.
Defined.

Lemma redSigRedTm {Γ l A B t u} {h : [Γ ||-Σ<l> A ≅ B]} :
  [Γ |- t ⤳* u : A] ->
  SigRedTm h u ->
  SigRedTm h t.
Proof.
  intros redtu ru; pose proof (whredL_conv (LRSig' h)).
  destruct ru as [nf]; exists nf; tea.
  now eapply red_redtmwf_trans.
Defined.

Lemma redSubstLeftTmEq {Γ A B t u v l} (RA : [Γ ||-<l> A ≅ B]) :
  [Γ ||-<l> u ≅ v : A | RA] ->
  [Γ |- t ⤳* u : A ] ->
  [Γ ||-<l> t ≅ v : A | RA].
Proof.
  intros Ruv redtu.
  pose proof (conv:= whredL_conv RA).
  revert t u v Ruv conv redtu ; indLR RA.
  - intros * [] **; unshelve econstructor; tea.
    1: (unshelve now eapply redURedTm); [| |tea].
    1: tea.
    assert (redtytu : [Γ |-[ ta ] t ⤳* u]) by (eapply redty_term; cbn in *; gtyping).
    eapply redTyRecBwd, redSubst; tea; now eapply redTyRecFwd.
  - intros * [] **; econstructor; tea.
    now eapply red_redtmwf_trans.
  - intros * ?? * [] **; unshelve econstructor; tea.
    1: now eapply redPiRedTm.
    all: cbn; eauto.
  - intros * [] **; econstructor; tea.
    now eapply red_redtmwf_trans.
  - intros * [] **; econstructor; tea.
    now eapply red_redtmwf_trans.
  - intros * ?? * [] **; unshelve econstructor; tea.
    1: now eapply redSigRedTm.
    all: cbn; eauto.
  - intros * ? * [] **; unshelve econstructor.
    4: tea.
    2: now eapply red_redtmwf_trans.
    all: cbn; eauto.
Qed.



Lemma redSubstTmEq {Γ A A' tl tr ul ur l} (RA : [Γ ||-<l> A ≅ A']) :
  [Γ ||-<l> ul ≅ ur : A | RA] ->
  [Γ |- tl ⤳* ul : A ] ->
  [Γ |- tr ⤳* ur : A' ] ->
  [Γ ||-<l> tl ≅ tr : A | RA].
Proof.
  intros.
  assert [Γ |- tr ⤳* ur : A ].
  1: eapply redtm_conv; tea; escape; now symmetry.
  eapply redSubstLeftTmEq; tea; symmetry.
  eapply redSubstLeftTmEq; tea; now symmetry.
Qed.

Lemma redSubstTmEq' {Γ A A' tl tr ul ur l} (RA : [Γ ||-<l> A ≅ A']) :
  [Γ ||-<l> ul ≅ ur : A | RA] ->
  [Γ |- tl ⤳* ul : A ] ->
  [Γ |- tr ⤳* ur : A' ] ->
  [Γ ||-<l> tl ≅ tr : A | RA] × [Γ ||-<l> tl ≅ ul : _ | lrefl RA] × [Γ ||-<l> tr ≅ ur : _ | urefl RA].
Proof.
  intros; split; [|split].
  + now eapply redSubstTmEq.
  + eapply redSubstLeftTmEq; tea; now eapply lrefl, irrLR.
  + eapply redSubstLeftTmEq; tea; now eapply urefl, irrLRConv.
Qed.

Lemma redwfSubstTmEq {Γ A t u v l} (RA : [Γ ||-<l> A]) :
  [Γ ||-<l> u ≅ v : A | RA] ->
  [Γ |- t :⤳*: u : A ] ->
  [Γ ||-<l> t ≅ v : A | RA].
Proof.
  intros ? []; now eapply redSubstLeftTmEq.
Qed.

End Reduction.
