(** Irrelevance for validity in D2-W: valid substitutions do
    not depend on the witness of validity of their context, and valid
    contexts, substitutions and types are symmetric and transitive.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Irrelevance.v at commit 9ca549d, up to
    transValid; the rest is in MLTTSigmaId_WeakJ.Validity.IrrelevancePER.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId_WeakJ.Syntax.All, MLTTSigmaId_WeakJ.GenericAll,
    LibLogRel.NotationsLogRel, MLTTSigmaId_WeakJ.LogicalRelation,
    MLTTSigmaId_WeakJ.LogicalRelation.Properties, MLTTSigmaId_WeakJ.Validity.Validity,
    .Induction, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Properties.
From Loquat.MLTTSigmaId_WeakJ.Validity Require Import Validity Induction.

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section Irrelevances.
Context `{GenericTypingProperties}.

Section VRIrrelevant.
Universes u1 u2 u3 u4 v1 v2 v3 v4.

Set Printing Universes.
Lemma VRirrelevant@{} Γ Γ' {veqsubst : forall Δ (h :[|-Δ]) (σ σ' : nat -> term), Type@{u3}} {veqsubst' : forall Δ (h :[|-Δ]) (σ σ' : nat -> term), Type@{v3}}
  (vr : VR@{u1 u2 u3 u4} Γ Γ' veqsubst) (vr' : VR@{v1 v2 v3 v4} Γ Γ'  veqsubst') :
  (forall Δ σ σ' wfΔ wfΔ', veqsubst Δ  wfΔ σ σ' <~> veqsubst' Δ wfΔ' σ σ').
Proof.
  revert veqsubst' vr'.  pattern Γ, Γ', veqsubst, vr.
  apply VR_rect; clear Γ Γ' veqsubst vr.
  - intros ? h; inversion h; intros; split; intros; constructor.
  - intros ???????? ih ? h; inversion h as [|?????? VΓad' VA' ]; subst.
    specialize (ih _ VΓad').
    intros; split; intros []; unshelve econstructor.
    1,2: now eapply ih.
    all: now eapply irrLR.
Qed.

Succeed Constraint u1 < v1.
Succeed Constraint v1 < u1.
Succeed Constraint u2 < v2.
Succeed Constraint v2 < u2.
Succeed Constraint u3 < v3.
Succeed Constraint v3 < u3.
Succeed Constraint u4 < v4.
Succeed Constraint v4 < u4.

End VRIrrelevant.


Lemma irrelevanceSubst {Γ Γ'} (VΓ VΓ' : [||-v Γ ≅ Γ']) {σ σ' Δ} (wfΔ wfΔ' : [|- Δ]) :
  [Δ ||-v σ ≅ σ' : Γ | VΓ | wfΔ ] -> [Δ ||-v σ ≅ σ' : Γ | VΓ' | wfΔ'].
Proof.
  eapply VRirrelevant; eapply VAd.adequate.
Qed.

Unset Printing Notations.
Lemma symSubst@{u1 u2 u3 u4} {Γ Γ'}
                     (VΓ  : VAdequate@{u3 u4} VR@{u1 u2 u3 u4} Γ Γ')
                     (VΓ'  : VAdequate@{u3 u4} VR@{u1 u2 u3 u4} Γ' Γ) :
  (* (VΓ VΓ' : [||-v Γ]) : *)
  forall {σ σ' Δ} (wfΔ wfΔ' : [|- Δ]),
  [Δ ||-v σ ≅ σ' : Γ | VΓ | wfΔ ] -> [Δ ||-v σ' ≅ σ : _ | VΓ' | wfΔ'].
Proof.
  revert VΓ'; induction Γ, Γ', VΓ using validity_rect; intros VΓ'.
  - rewrite (invValidityEmpty VΓ'). constructor.
  - pose proof (x := invValiditySnoc VΓ').
    destruct x as [lA'[ VΓ'' [VA' ->]]].
    intros ????? [tleq hdeq].
    pose (tleq' := IHVΓ VΓ'' _ _ _ wfΔ wfΔ' tleq).
    exists tleq'; now eapply symLR, irrLR.
Qed.

Lemma symValidTy {Γ Γ' l A B} {VΓ : [||-v Γ ≅ Γ']} (VΓ' : [||-v Γ' ≅ Γ]) :
  [Γ ||-v<l> A ≅ B | VΓ] -> [Γ' ||-v<l> B ≅ A | VΓ'].
Proof.
  intros; constructor; intros; symmetry.
  now unshelve (eapply validTyExt; tea; now eapply symSubst).
Qed.

Lemma symValid {Γ Γ'} : [||-v Γ ≅ Γ'] -> [||-v Γ' ≅ Γ].
Proof.
  intros VΓ; induction Γ, Γ', VΓ using validity_rect.
  - apply validEmpty.
  - now eapply (validSnoc IHVΓ), symValidTy.
Qed.


Lemma convSubst {Γ Γ' Γ''}
  (VΓ : [||-v Γ ≅ Γ']) (VΓ' : [||-v Γ ≅ Γ'']) :
  forall {Δ} (wfΔ : [|- Δ]) {σ σ'},
  [Δ ||-v σ ≅ σ' : _ | VΓ | wfΔ ] ->
  [Δ ||-v σ ≅ σ' : _ | VΓ' | wfΔ ].
Proof.
  revert Γ' VΓ; indValid VΓ'.
  - constructor.
  - intros * ih ? VΓ0 *; pose proof (invValidity VΓ0) as (?&?&?&?&?&e&h); subst; cbn in h; subst.
    intros [tl hd]; pose proof (tl' := ih _ _ _ _ _ _ tl).
    exists tl'; now eapply irrLREqCum.
Qed.

Lemma convSubst' {Γ Γ' Γ''}
  (VΓ : [||-v Γ' ≅ Γ]) (VΓ' : [||-v Γ'' ≅ Γ]) :
  forall {Δ} (wfΔ : [|- Δ]) {σ σ'},
  [Δ ||-v σ ≅ σ' : _ | VΓ' | wfΔ ] ->
  [Δ ||-v σ ≅ σ' : _ | VΓ | wfΔ ].
Proof.
  intros; unshelve (eapply symSubst, convSubst, symSubst; tea);
  tea; now eapply symValid.
Qed.

Lemma convValidTy {Γ Γ' Γ''}
  (VΓ : [||-v Γ ≅ Γ']) (VΓ' : [||-v Γ ≅ Γ'']) {l A B} :
  [_ ||-v<l> A ≅ B | VΓ] -> [_ ||-v<l> A ≅ B | VΓ'].
Proof. intros VA; constructor; intros; eapply validTyExt; tea; now eapply convSubst. Qed.

Lemma convValidTy' {Γ Γ' Γ''}
  (VΓ : [||-v Γ ≅ Γ']) (VΓ' : [||-v Γ'' ≅ Γ']) {l A B} :
  [_ ||-v<l> A ≅ B | VΓ] -> [_ ||-v<l> A ≅ B | VΓ'].
Proof.
  intros ?%(symValidTy (symValid VΓ)).
  unshelve now eapply symValidTy, convValidTy.
  now apply symValid.
Qed.


Lemma transSubst {Γ Γ' Γ''}
  (VΓ : [||-v Γ ≅ Γ']) (VΓ' : [||-v Γ' ≅ Γ'']) (VΓ'' : [||-v Γ ≅ Γ'']) :
  forall {σ σ' σ'' Δ} (wfΔ : [|- Δ]),
    [Δ ||-v σ ≅ σ' : _ | VΓ | wfΔ ] ->
    [Δ ||-v σ' ≅ σ'' : _ | VΓ' | wfΔ ] ->
    [Δ ||-v σ ≅ σ'' : _ | VΓ'' | wfΔ ].
Proof.
  revert  Γ' VΓ VΓ'; indValid VΓ''.
  - constructor.
  - intros ????? VΓ VA ih ? VΓ0'.
    pose proof (invValidity VΓ0') as (?&?&?&?&?&e&?); subst; cbn in *.
    intros VΓ'; pose proof (invValiditySnoc VΓ') as (?&?&?&?); subst.
    intros ???? wfΔ [tl hd] [tl' hd'].
    pose (tl'' := ih _ _ _ _ _ _ _ _ tl tl').
    exists tl''; etransitivity; [now eapply irrLR|].
    eapply irrLRCum; tea; symmetry; now eapply validTyExt.
Qed.

Lemma ureflValidTy {Γ Γ' l A B} (VΓ : [||-v Γ ≅ Γ']) (VΓ' : [||-v Γ' ≅ Γ']) :
  [Γ ||-v<l> A ≅ B | VΓ] -> [Γ' ||-v<l> B ≅ B | VΓ'].
Proof.
  constructor; intros; etransitivity.
  2: eapply validTyExt; tea; now eapply convSubst'.
  symmetry; eapply validTyExt; tea.
  unshelve eapply convSubst'; [| tea|].
  unshelve (eapply transSubst; tea; now eapply symSubst); tea.
Qed.

Lemma ureflValid {Γ Γ'} (VΓ : [||-v Γ ≅ Γ']) : [||-v Γ' ≅ Γ'].
Proof.
  indValid VΓ; [apply validEmpty|].
  intros ????? ? VA ih; eapply (validSnoc ih).
  now eapply ureflValidTy.
Qed.

Lemma irrLvlValidTy {Γ Γ' l l' A B C} (VΓ : [||-v Γ ≅ Γ']) :
  [Γ ||-v<l> A ≅ B | VΓ ] -> [Γ ||-v<l'> B ≅ C | VΓ] -> [Γ ||-v<l> B ≅ C | VΓ].
Proof.
  constructor; intros.
  eapply transLR; [eapply urefl|];  eapply validTyExt; tea.
  unshelve (eapply transSubst; [|eapply convSubst, symSubst]; tea).
  2: now eapply symValid.
  now eapply ureflValid.
Qed.

Lemma transValidTy {Γ Γ' Γ'' l l' A B C}
  (VΓ : [||-v Γ ≅ Γ']) (VΓ' : [||-v Γ' ≅ Γ'']) (VΓ'' : [||-v Γ ≅ Γ'']) :
  [Γ ||-v<l> A ≅ B | VΓ ] -> [Γ' ||-v<l'> B ≅ C | VΓ'] -> [Γ ||-v<l> A ≅ C | VΓ''].
Proof.
  constructor; intros; etransitivity; eapply validTyExt; tea.
  2: eapply irrLvlValidTy; [now eapply convValidTy|now eapply convValidTy'].
  eapply transSubst; tea.
  unshelve now eapply convSubst, symSubst.
  now eapply symValid.
  Unshelve. now apply symValid.
Qed.

Lemma transValid {Γ Γ' Γ''} : [||-v Γ ≅ Γ'] -> [||-v Γ' ≅ Γ''] -> [||-v Γ ≅ Γ''].
Proof.
  intros VΓ; revert Γ''; indValid VΓ.
  - easy.
  - intros * VA ih ? VΓ0.
    pose proof (invValidity VΓ0) as (?&?&?&VΓ'&?&e&?); subst; cbn in *; subst.
     eapply (validSnoc (ih _ VΓ')), transValidTy; tea.
Qed.


End Irrelevances.
