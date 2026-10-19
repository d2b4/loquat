(** Escape for the logical relation of the MLTT core: reducible types and
    terms are well typed, and reducibly equal ones are convertible.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Escape.v at commit 9ca549d. The cases for
    Σ types and identity types are removed.

    System: MLTT. Layer: semantic metatheory.
    Dependencies: MLTT.Syntax.All, MLTT.GenericAll,
    LibLogRel.NotationsLogRel, MLTT.LogicalRelation,
    MLTT.LogicalRelation.Induction, .Inversion, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTT.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTT Require Import GenericAll LogicalRelation.
From Loquat.MLTT.LogicalRelation Require Import Induction Inversion.

Set Universe Polymorphism.

Section Escapes.
  Context `{GenericTypingProperties}.

  Lemma escapeTy {l Γ A B} (lr : [Γ ||-< l > A ≅ B]) :
      [Γ |- A] × [Γ |- B] × [Γ |- A ≅ B].
  Proof.
    indLR lr.
    - intros []; prod_splitter; [ | | eapply convty_exp]; gen_typing.
    - intros []; prod_splitter; [ | | eapply convty_exp]; gen_typing.
    - intros [???? [] []] _ _; prod_splitter;[ | | eapply convty_exp]; gtyping.
    - intros []; prod_splitter; [| |eapply convty_exp]; gtyping.
    - intros []; prod_splitter; [| |eapply convty_exp]; gtyping.
  Qed.

  Lemma escape {l Γ A B} :
      [Γ ||-< l > A ≅ B] ->
      [Γ |- A].
  Proof.
    apply escapeTy.
  Qed.

  Lemma escapeEq {l Γ A B} (lr : [Γ ||-< l > A ≅ B]) :
      [Γ |- A ≅ B].
  Proof.
    now eapply escapeTy.
  Qed.

  Lemma escapeTm {l Γ A B t u} (lr : [Γ ||-< l > A ≅ B]) :
    [Γ ||-< l > t ≅ u : A | lr ] ->
    [Γ |- t : A] × [Γ |- u : A] × [Γ |- t ≅ u : A].
  Proof.
    generalize (whredL_conv lr); caseLR lr.
    - intros RU ? [[] []]; prod_splitter.
      1,2: (eapply ty_conv; [gtyping|now symmetry]).
      destruct RU; eapply convtm_wfexp; gtyping.
    - intros neA ? []; prod_splitter.
      1,2: (eapply ty_conv; [gtyping|now symmetry]).
      destruct neA; cbn in *; eapply convtm_wfexp.
      1-3: gtyping.
      2: now eapply urefl.
      eapply convtm_convneu; tea.
      constructor; now eapply convneu_whne.
    - intros ΠA ? [[] []]; cbn in *; prod_splitter.
      1,2: (eapply ty_conv; [gtyping|now symmetry]).
      destruct ΠA as [???? []]; cbn in *.
      eapply convtm_wfexp.
      1-3: gtyping.
      2: now eapply lrefl.
      tea.
    - intros NA ? []; prod_splitter.
      1,2: (eapply ty_conv; [gtyping|now symmetry]).
      destruct NA; eapply convtm_wfexp.
      1-3: gen_typing.
      2: now eapply urefl.
      tea.
    - intros EA ? [???? []]; prod_splitter.
      1,2: (eapply ty_conv; [gtyping|now symmetry]).
      destruct EA; eapply convtm_wfexp.
      1-3: gen_typing.
      2: now eapply urefl.
      eapply convtm_convneu; tea; constructor.
  Qed.


  Definition escapeTerm {l Γ t u A} (lr : [Γ ||-< l > A ]) :
    [Γ ||-< l > t ≅ u : A | lr ] ->
    [Γ |- t : A].
  Proof. apply escapeTm. Qed.

  Definition escapeEqTerm {l Γ t u A} (lr : [Γ ||-< l > A ]) :
    [Γ ||-< l > t ≅ u : A | lr ] ->
    [Γ |- t ≅ u : A].
  Proof. apply escapeTm. Qed.

  Lemma escapeConv {l Γ A B} (RA : [Γ ||-<l> A ≅ B]) :
    [Γ ||-<l> A ≅ B] ->
    [Γ |- B].
  Proof. apply escapeTy. Qed.

End Escapes.


Ltac escape :=
  repeat lazymatch goal with
  | [H : [_ ||-< _ > _] |-  _ ] =>
    try
     (let Xl := fresh "EscL" H in
      let Xr := fresh "EscR" H in
      let X := fresh "Esc" H in
      pose proof (escapeTy H) as (Xl & Xr & X) );
    block H
  | [H : [_ ||-<_> _ ≅ _  : _ | ?RA ] |- _] =>
    try
     (let Xl := fresh "EscL" H in
      let Xr := fresh "EscR" H in
      let X := fresh "Esc" H in
      pose proof (escapeTm RA H) as (Xl & Xr & X) );
      block H
  end; unblock.
