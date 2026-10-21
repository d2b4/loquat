(** Closure of the logical relation of the MLTT core under weak-head
    expansion of types and terms, and its converse for weak-head normal
    forms.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Reduction.v at commit 9ca549d. The cases for
    Σ types and identity types are removed. red_redtywf_trans and
    red_redtmwf_trans are LibLogRel.LogRelReductionLemmas's, named here
    by abbreviations.

    System: MLTT. Layer: semantic metatheory.
    Dependencies: MLTT.Syntax.All, MLTT.GenericAll,
    LibLogRel.NotationsLogRel, MLTT.LogicalRelation,
    MLTT.LogicalRelation.Induction, .Inversion, .Escape, .Irrelevance,
    .Transitivity, .TransitivityConsequences,
    LibLogRel.LogRelReductionLemmas.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTT.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTT Require Import GenericAll LogicalRelation.
From Loquat.MLTT.LogicalRelation Require Import Induction Inversion Escape Irrelevance
  Transitivity TransitivityConsequences.
From Loquat.LibLogRel Require LogRelReductionLemmas.

Notation red_redtywf_trans := LogRelReductionLemmas.red_redtywf_trans.
Notation red_redtmwf_trans := LogRelReductionLemmas.red_redtmwf_trans.

Set Universe Polymorphism.

Section Reduction.
Context `{GenericTypingProperties}.

Set Printing Primitive Projection Parameters.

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
Defined. (* data: a witness in Type; matches and projections on it reduce *)

Lemma redPiRedTm {Γ l A B t u} {h : [Γ ||-Π<l> A ≅ B]} :
  [Γ |- t ⤳* u : A] ->
  PiRedTm h u ->
  PiRedTm h t.
Proof.
  intros redtu ru; pose proof (whredL_conv (LRPi' h)).
  destruct ru as [nf]; exists nf; tea.
  now eapply red_redtmwf_trans.
Defined. (* data: a witness in Type; matches and projections on it reduce *)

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
Qed.

Lemma redFwd' {Γ l A B} (lr : [Γ ||-<l> A ≅ B]) :
  [Γ ||-<l> A ≅ (whredtyL lr).(tyred_whnf)] × [Γ ||-<l> B ≅ (whredtyR lr).(tyred_whnf)].
Proof.
  split.
  - eapply redSubst; [eapply lrefl, redFwd|]; gtyping.
  - eapply redSubst; [eapply urefl, redFwd|]; gtyping.
Qed.

Lemma redFwdURedTm {Γ l l' A B t} {h : [Γ ||-U<l> A ≅ B]}
  (Rt : URedTm l' Γ t) : URedTm l' Γ (URedTm.te Rt).
Proof.
  destruct Rt; econstructor; cbn; tea.
  eapply redtmwf_refl; gtyping.
Defined. (* data: a witness in Type; matches and projections on it reduce *)

Lemma redFwdPiRedTm {Γ l A B t} {ΠA : [Γ ||-Π<l> A ≅ B]}
  (Rt : PiRedTm ΠA t) : PiRedTm ΠA (PiRedTmEq.nf Rt).
Proof.
  destruct Rt; econstructor; cbn; tea.
  cbn in *; eapply redtmwf_refl; gtyping.
Defined. (* data: a witness in Type; matches and projections on it reduce *)

Lemma redTmFwd {Γ l A B t u} {RA : [Γ ||-<l> A ≅ B]}
  (Rtu : [Γ ||-<l> t ≅ u : A | RA]) :
  [Γ ||-<l> (whredtmL Rtu).(tmred_whnf) ≅ (whredtmR Rtu).(tmred_whnf) : _  | RA].
Proof.
  revert Rtu; caseLR RA; intros h []; cbn in *; unshelve econstructor.
  all: try match goal with
    | [|- URedTm _ _ _] => tea ; (unshelve now eapply redFwdURedTm) ; [| | | tea]
    | [|- PiRedTm _ _] => tea ; now eapply redFwdPiRedTm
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
