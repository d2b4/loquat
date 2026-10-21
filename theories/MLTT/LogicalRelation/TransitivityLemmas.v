(** The cases of transitivity of the logical relation of the MLTT core
    for neutral and Π types, and the statement they prove.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Transitivity.v at commit 9ca549d, its
    section TransitivityLemmas. The cases for Σ types and identity types
    are removed.

    System: MLTT. Layer: semantic metatheory.
    Dependencies: MLTT.Syntax.All, MLTT.GenericAll,
    LibLogRel.NotationsLogRel, MLTT.LogicalRelation,
    MLTT.LogicalRelation.Induction, .Inversion, .Escape, .Irrelevance,
    .Symmetry, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTT.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTT Require Import GenericAll LogicalRelation.
From Loquat.MLTT.LogicalRelation Require Import Induction Inversion Escape Irrelevance Symmetry.

Set Universe Polymorphism.
Set Printing Universes.
Set Printing Primitive Projection Parameters.
Set Primitive Projections.

Section Transitivity.
  Context `{GenericTypingProperties}.

  Section TransitivityLemmas.
  Universe i j k l i' j' k' l' v.

  Notation "A <≈> B" := (prod@{v v} (A -> B) (B -> A)) (at level 90).

  Record trans {Γ l1 l2 A B C}
   {RAB : [LogRel@{i j k l} l1 | Γ ||- A ≅ B]}
   {RBC : [LogRel@{i' j' k' l'} l2 | Γ ||- B ≅ C]}
  := {
    transRed : [LogRel@{i j k l} l1 | Γ ||- A ≅ C] ;
    transRedTm : forall t u v,
      [_ ||-<l1> t ≅ u : _ | RAB] ->
      [_ ||-<l2> u ≅ v : _ | RBC] ->
      [_ ||-<l1> t ≅ v : _ | transRed ]
  }.

  Arguments trans {_ _ _ _ _ _}.

  Section ConducheHelper.
    Context {Γ l1 l2 A B C}
      {RAB : [LogRel@{i j k l} l1 | Γ ||- A ≅ B]}
      {RBC : [LogRel@{i' j' k' l'} l2 | Γ ||- B ≅ C]}
      (RAC : trans RAB RBC)
      {a b} (hab : [Γ ||-<l1> a ≅ b : _ | RAC.(transRed)]).

      #[local]
      Lemma factor_right : [Γ ||-<l2> a ≅ b : _ | RBC].
      Proof.
        now eapply (symLR RBC).(symRedTm), irrLR, (symLR RAC.(transRed)).(symRedTm).
      Qed.

      #[local]
      Lemma factor_left : [Γ ||-<l1> a ≅ a : _ | RAB].
      Proof.
        eapply irrLR, RAC.(transRedTm).
        2: eapply irrLR, (symLR RAB).(symRedTm).
        all: now eapply irrLR.
      Qed.

      Definition factor : [Γ ||-<l1> a ≅ a : _ | RAB] × [Γ ||-<l2> a ≅ b : _ | RBC] :=
        (factor_left, factor_right).
  End ConducheHelper.

  Definition transPolyRed {Γ l1 l2 A1 B1 C1 A2 B2 C2}
    (PAB : PolyRed@{i j k l} Γ l1 A1 B1 A2 B2)
    (PBC : PolyRed@{i' j' k' l'} Γ l2 B1 C1 B2 C2)
    (ihdom : forall Δ (ρ : Δ ≤ Γ) (h : [|- Δ]) l2 C (RBC : [Δ ||-< l2 > B1⟨ρ⟩ ≅ C]),
      trans (PolyRed.shpRed PAB ρ h) RBC)
    (ihcod : forall Δ a b (ρ : Δ ≤ Γ) (h : [|- Δ])
      (ha : [PolyRed.shpRed PAB ρ h | Δ ||- a ≅ b: _]) l2 C
      (RBC : [Δ ||-< l2 > B2[b .: ρ >> tRel] ≅ C]),
      trans (PolyRed.posRed PAB ρ h ha) RBC) :
    PolyRed@{i j k l} Γ l1 A1 C1 A2 C2.
  Proof.
    unshelve econstructor.
    - intros; unshelve eapply transRed, ihdom.
      2: eapply PBC.(PolyRed.shpRed).
      all: tea.
    - cbn; intros ????? hab.
      pose proof (factor _ hab) as [haa hab'].
      unshelve eapply transRed, ihcod.
      2: now eapply PBC.(PolyRed.posRed).
      all: tea.
  Qed.

  Context {Γ : context} {l1 l2 : TypeLevel} {A B C : term}.

  Definition transLRne (neAB : [Γ ||-ne A ≅ B]) (neBC : [Γ ||-ne B ≅ C]) :
    neRedTy.tyL neBC = neRedTy.tyR neAB ->
    trans (LRne_ l1 neAB) (LRne_ l2 neBC).
  Proof.
    unshelve econstructor.
    + apply LRne_; destruct neAB, neBC;  unshelve econstructor.
      3,4: tea.
      cbn in *; subst; now etransitivity.
    + cbn; intros ??? rtu ruv.
      pose proof (whredtm_det (whredtmR rtu) (whredtmL ruv)).
      assert [Γ |- neRedTy.tyL neBC ≅ neRedTy.tyL neAB].
      1:{ symmetry; destruct neBC, neAB; cbn in *; subst;
        eapply convty_term, convtm_convneu; tea; constructor. }
      destruct rtu, ruv; cbn in *; subst.
      econstructor; cbn; [tea|..].
      * eapply redtmwf_conv; tea.
      * etransitivity; tea; now eapply convneu_conv.
  Qed.

  Section transΠ.
    Context (ΠAB : [Γ ||-Π<l1> A ≅ B]) (ΠBC : [Γ ||-Π<l2> B ≅ C])
      (ihdom : forall Δ (ρ : Δ ≤ Γ) (h : [|- Δ]) l2 C (RBC : [Δ ||-< l2 > (ParamRedTy.domR ΠAB)⟨ρ⟩ ≅ C]),
        trans (PolyRed.shpRed ΠAB ρ h) RBC)
      (ihcod : forall Δ a b (ρ : Δ ≤ Γ) (h : [|- Δ])
        (ha : [PolyRed.shpRed ΠAB ρ h | Δ ||- a ≅ b: _]) l2 C
        (RBC : [Δ ||-< l2 > (ParamRedTy.codR ΠAB) [b .: ρ >> tRel] ≅ C]),
        trans (PolyRed.posRed ΠAB ρ h ha) RBC)
      (eqdom : ParamRedTy.domL ΠBC = ParamRedTy.domR ΠAB)
      (eqcod : ParamRedTy.codL ΠBC = ParamRedTy.codR ΠAB).

    Let eqΠ : outTyL ΠBC = outTyR ΠAB.
    Proof. cbn; now rewrite eqdom, eqcod. Qed.

    Definition transΠ : [Γ ||-Π<l1> A ≅ C].
    Proof.
      destruct ΠAB, ΠBC; econstructor; tea; cbn in *; subst.
      1,2: now etransitivity.
      now eapply transPolyRed.
    Defined. (* data: a witness in Type; matches and projections on it reduce *)

    #[local]
    Definition piRedTmLeft {t} : PiRedTm ΠAB t -> PiRedTm transΠ t.
    Proof.
      intros [?? isfun]; cbn in *; econstructor; tea.
      destruct isfun as [???? eqbody|]; constructor; tea.
      intros; unshelve eapply irrLR, eqbody; tea.
      now eapply irrLR.
    Defined. (* data: a witness in Type; matches and projections on it reduce *)

    #[local]
    Definition piRedTmRight {t} : PiRedTm ΠBC t -> PiRedTm transΠ t.
    Proof.
      intros [?? isfun]; econstructor; cbn in *.
      1: eapply redtmwf_conv; tea; rewrite eqΠ; symmetry; eapply ParamRedTy.eq.
      destruct isfun as [???? eqbody|]; constructor; tea.
      - etransitivity; tea; cbn; rewrite eqdom; apply ParamRedTy.eqdom.
      - intros ??? ρ h hab.
        cbn in *; destruct ΠAB; cbn in *; subst; cbn.
        unshelve epose proof (factor (ihdom _ ρ h _ _ (PolyRed.shpRed ΠBC ρ h)) _) as [haa hab'].
        3: eapply irrLR, hab.
        unshelve eapply irrLR, ihcod.
        9: now unshelve eapply eqbody.
        1,2: tea.
        eapply (symLR _).(symRedTm).
        unshelve eapply irrLR, eqbody; tea.
        now eapply irrLR, (symLR _).(symRedTm).
      - eapply convneu_conv; tea; cbn; rewrite eqΠ; symmetry; apply ParamRedTy.eq.
    Defined. (* data: a witness in Type; matches and projections on it reduce *)

    Definition transLRΠ : trans (LRPi' ΠAB) (LRPi' ΠBC).
    Proof.
      exists (LRPi' transΠ); intros ??? [? ru ? appl] [ru' ? ? appr].
      pose proof (equ := whredtm_det (whredtm ru) (whredtm ru')); cbn in equ.
      unshelve econstructor.
      - now eapply piRedTmLeft.
      - now eapply piRedTmRight.
      - cbn; etransitivity; tea.
        replace (PiRedTmEq.nf ru) with (PiRedTmEq.nf ru').
        eapply convtm_conv; tea; cbn in *; rewrite eqΠ; symmetry;apply ParamRedTy.eq.
      - intros ????? hab.
        cbn in *; destruct ΠAB; cbn in *; subst; cbn.
        unshelve epose proof (factor (ihdom _ ρ h _ _ (PolyRed.shpRed ΠBC ρ h)) _) as [haa hab'].
        3: eapply irrLR, hab.
        unshelve eapply irrLR, ihcod.
        8: eapply appl.
        3,4: tea.
        3: now eapply PolyRed.posRed.
        replace (PiRedTmEq.nf ru) with (PiRedTmEq.nf ru').
        unshelve eapply appr; tea.
    Qed.

  End transΠ.

  End TransitivityLemmas.

End Transitivity.

Arguments trans {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _ _.
