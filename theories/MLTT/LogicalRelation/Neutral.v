(** Reflection for the logical relation of the MLTT core: well-typed
    neutral terms related by neutral conversion are reducibly equal at
    every reducible type, and in particular so is the last variable.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Neutral.v at commit 9ca549d. The cases for
    Σ types and identity types are removed.

    System: MLTT. Layer: semantic metatheory.
    Dependencies: MLTT.Syntax.All, MLTT.GenericAll,
    LibLogRel.NotationsLogRel, MLTT.LogicalRelation,
    MLTT.LogicalRelation.Induction, .Inversion, .Escape, .Irrelevance,
    .Symmetry, .Transitivity, .TransitivityConsequences, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTT.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTT Require Import GenericAll LogicalRelation.
From Loquat.MLTT.LogicalRelation Require Import Induction Inversion Escape Irrelevance
  Symmetry Transitivity TransitivityConsequences.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section Neutral.
Context `{GenericTypingProperties}.

Definition neu {l Γ A B} : [Γ |- A] -> [Γ |- B] -> [ Γ |- A ~ B : U] -> [Γ ||-<l> A ≅ B].
Proof.
  intros; apply LRne_.
  exists A B ; tea; gtyping.
Defined. (* data: a witness in Type; matches and projections on it reduce *)

Lemma neU {l l' Γ A B n n'} (h : [Γ ||-U<l> A ≅ B]) :
  [Γ |- n : A] ->
  [Γ |- n ~ n' : A] ->  URedTm l' Γ n.
Proof.
  assert [Γ |- A ≅ U] by (destruct h; gen_typing).
  intros; exists n.
  * eapply redtmwf_conv; tea; now eapply redtmwf_refl.
  * now eapply NeType, convneu_whne.
Defined. (* data: a witness in Type; matches and projections on it reduce *)

Definition reflect {l Γ A B} (RA : [Γ ||-<l> A ≅ B]) :=
 forall n n',
    [Γ |- n : A] ->
    [Γ |- n' : A] ->
    [Γ |- n ~ n' : A] ->
    [Γ ||-<l> n ≅ n' : _ | RA].

Lemma reflect_diag {l Γ A B} (RA : [Γ ||-<l> A ≅ B]) (c : reflect RA) :
  forall n, [Γ |- n : A] -> [Γ |- n ~ n : A] -> [Γ ||-<l> n : A | RA].
Proof.
  intros; eapply c.
  all: eassumption.
Qed.

Lemma reflect_var0 {l Γ A A' B'} (RA : [Γ ,, A ||-<l> A' ≅ B']) :
  reflect RA ->
  [Γ ,, A |- A⟨↑⟩ ≅ A'] ->
  [Γ |- A] ->
  [Γ ,, A ||-<l> tRel 0 : A' | RA].
Proof.
  intros cRA conv HA.
  assert [Γ ,, A |- tRel 0 : A'].
  1:{
    eapply ty_conv; tea; escape.
    unshelve eapply (ty_var _ (in_here _ _)).
    now eapply wfc_wft.
  }
  eapply reflect_diag; tea.
  eapply convneu_var; tea.
Qed.

Lemma reflect_U {l Γ A B} (h : [Γ ||-U<l> A ≅ B]) : reflect (LRU_ h).
Proof.
  assert [Γ |- A ≅ U] by (destruct h; gen_typing).
  intros n n' tyn tyn' conv.
  exists (neU h tyn conv) (neU h tyn' (symmetry conv)).
  * cbn; eapply convtm_convneu; [constructor|]; now eapply convneu_conv.
  * eapply redTyRecBwd, neu.
    1,2: gtyping.
    now eapply convneu_conv.
Qed.

Lemma reflect_ne {l Γ A B} (RA : [Γ ||-ne A ≅ B]) : reflect (LRne_ l RA).
Proof.
  intros ? **. pose proof (h := whredL_conv (LRne_ l RA)); cbn in h.
  exists n n'; cbn.
  1,2: eapply redtmwf_refl ; eapply ty_conv; gen_typing.
  gen_typing.
Qed.

Section ReflectPi.
Context {l Γ A B} (RA : [Γ ||-Π< l > A ≅ B]).

Let convΠ : [Γ |- A ≅ outTyL RA] := whredL_conv (LRPi' RA).

#[local]
Definition funred {n} : [Γ |- n : A] -> [Γ |- n ~ n : A] -> PiRedTm RA n.
Proof.
  intros. exists n; cbn.
  - now eapply redtmwf_refl, ty_conv.
  - constructor; now eapply convneu_conv.
Defined. (* data: a witness in Type; matches and projections on it reduce *)

Lemma reflect_Pi
  (ihdom : forall (Δ : context) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ]),
        reflect (PolyRed.shpRed RA ρ h))
  (ihcod : forall (Δ : context) (a b : term) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ])
          (ha : [PolyRed.shpRed RA ρ h | Δ ||- a ≅ b: _]),
        reflect (PolyRed.posRed RA ρ h ha))
  : reflect (LRPi' RA).
Proof.
  destruct (ParamRedTy.redL RA).
  intros ???? h.
  pose proof (lrefl h); pose proof (urefl h).
  unshelve econstructor.
  1,2: now apply funred.
  * cbn; eapply convtm_eta ; tea.
    1-4: first [now eapply ty_conv| constructor; now eapply convneu_conv].
    rewrite <-(@var0_wk1_id Γ RA.(ParamRedTy.domL) RA.(ParamRedTy.codL)).
    assert [Γ,, PiRedTy.domL RA |-[ ta ] tRel 0 : (PiRedTy.domL RA)⟨@wk1 Γ (PiRedTy.domL RA)⟩]
    by (rewrite wk1_ren_on; eapply ty_var0; now destruct RA as [???? []]).
    unshelve eapply escapeTm, ihcod.
    2: gtyping.
    2: eapply reflect_var0; [eapply ihdom| | eassumption].
    all: erewrite <-!wk1_ren_on.
    2,3: now eapply ty_app_ren.
    1: apply convty_wk; [gtyping| destruct RA; now eapply lrefl].
    eapply convneu_app_ren; tea.
    eapply escapeTm, ihdom; tea; now apply convneu_var.
    Unshelve. gtyping.
  * cbn; intros; apply ihcod; cbn.
    + escape; now eapply ty_app_ren.
    + eapply ty_conv.
      1: escape; now eapply ty_app_ren.
      pose proof (kripkeLRlrefl (PolyRed.posRed RA) _ _ hab).
      escape; now symmetry.
    + eapply convneu_app_ren.
      1,2: eassumption.
      now escape.
Qed.

End ReflectPi.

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

Lemma reflectLR {l Γ A B} (RA : [Γ ||-<l> A ≅ B]) : reflect RA.
Proof.
  indLR RA; intros.
  - now apply reflect_U.
  - now apply reflect_ne.
  - now apply reflect_Pi.
  - now apply reflect_Nat.
  - now apply reflect_Empty.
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
