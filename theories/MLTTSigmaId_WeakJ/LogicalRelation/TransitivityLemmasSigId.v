(** The cases of transitivity of the logical relation of D2-W for Σ
    types and identity types.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Transitivity.v at commit 9ca549d, the
    sections transΣ and transId of its section TransitivityLemmas; the
    rest of that section is in
    MLTTSigmaId_WeakJ.LogicalRelation.TransitivityLemmas.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: MLTTSigmaId_WeakJ.Syntax.All, MLTTSigmaId_WeakJ.GenericAll,
    LibLogRel.NotationsLogRel, MLTTSigmaId_WeakJ.LogicalRelation,
    MLTTSigmaId_WeakJ.LogicalRelation.Induction, .Escape, .Irrelevance,
    .Symmetry, .TransitivityLemmas, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll LogicalRelation.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation Require Import Induction Escape Irrelevance Symmetry
  TransitivityLemmas.

Set Universe Polymorphism.
Set Printing Universes.
Set Printing Primitive Projection Parameters.
Set Primitive Projections.

Section TransitivitySigId.
  Context `{GenericTypingProperties}.
  Context {Γ : context} {l1 l2 : TypeLevel} {A B C : term}.

  Section transΣ.
    Context (ΣAB : [Γ ||-Σ<l1> A ≅ B]) (ΣBC : [Γ ||-Σ<l2> B ≅ C])
      (ihdom : forall Δ (ρ : Δ ≤ Γ) (h : [|- Δ]) l2 C (RBC : [Δ ||-< l2 > (ParamRedTy.domR ΣAB)⟨ρ⟩ ≅ C]),
        trans (PolyRed.shpRed ΣAB ρ h) RBC)
      (ihcod : forall Δ a b (ρ : Δ ≤ Γ) (h : [|- Δ])
        (ha : [PolyRed.shpRed ΣAB ρ h | Δ ||- a ≅ b: _]) l2 C
        (RBC : [Δ ||-< l2 > (ParamRedTy.codR ΣAB) [b .: ρ >> tRel] ≅ C]),
        trans (PolyRed.posRed ΣAB ρ h ha) RBC)
      (eqdom : ParamRedTy.domL ΣBC = ParamRedTy.domR ΣAB)
      (eqcod : ParamRedTy.codL ΣBC = ParamRedTy.codR ΣAB).

    Let eqΣ : outTyL ΣBC = outTyR ΣAB.
    Proof. cbn; now rewrite eqdom, eqcod. Qed.

    Definition transΣ : [Γ ||-Σ<l1> A ≅ C].
    Proof.
      destruct ΣAB, ΣBC; econstructor; tea; cbn in *; subst.
      1,2: now etransitivity.
      now eapply transPolyRed.
    Defined.

    #[local]
    Definition sigRedTmLeft {t} : SigRedTm ΣAB t -> SigRedTm transΣ t.
    Proof.
      intros [?? ispair]; cbn in *; econstructor; tea.
      destruct ispair as [???????? rfst rsnd|].
      2:now constructor.
      unshelve eapply PairLRPair; tea.
      - intros ; now unshelve eapply irrLR, rfst.
      - intros ; now unshelve eapply irrLR, rsnd.
    Defined.

    #[local]
    Definition sigRedTmRight {t} : SigRedTm ΣBC t -> SigRedTm transΣ t.
    Proof.
      intros [?? ispair]; econstructor; cbn in *.
      1: eapply redtmwf_conv; tea; rewrite eqΣ; symmetry; eapply ParamRedTy.eq.
      destruct ispair as [???????? rfst rsnd|].
      2: constructor; eapply convneu_conv; tea; cbn; rewrite eqΣ; symmetry; apply ParamRedTy.eq.
      unshelve eapply PairLRPair; tea.
      1,4: intros; now unshelve now eapply (symLR _).(symRedTm), irrLR, (symLR _).(symRedTm).
      1: etransitivity; tea; cbn; rewrite eqdom; apply ParamRedTy.eqdom.
      etransitivity; tea; cbn; destruct ΣAB as [???????? PAB]; cbn in *; subst.
      erewrite 2!eq_subst_scons; eapply escapeEq.
      unshelve eapply PAB.(PolyRed.posRed).
      2: unshelve eapply (symLR _).(symRedTm), irrLR, rfst.
      all: gtyping.
    Defined.

    Definition transLRΣ : trans (LRSig' ΣAB) (LRSig' ΣBC).
    Proof.
      exists (LRSig' transΣ); intros ??? [? ru ? fsttu sndtu] [ru' ? ? fstuv snduv].
      pose proof (equ := whredtm_det (whredtm ru) (whredtm ru')); cbn in equ.
      unshelve econstructor.
      - now eapply sigRedTmLeft.
      - now eapply sigRedTmRight.
      - intros.
        cbn in *; destruct ΣAB; cbn in *; subst; cbn.
        unshelve (eapply irrLR, ihdom; [eapply fsttu|]).
        5: replace (SigRedTmEq.nf ru) with (SigRedTmEq.nf ru'); now unshelve apply fstuv.
        tea.
      - cbn; etransitivity; tea.
        replace (SigRedTmEq.nf ru) with (SigRedTmEq.nf ru').
        eapply convtm_conv; tea; cbn in *; rewrite eqΣ; symmetry;apply ParamRedTy.eq.
      - intros.
        cbn in *; destruct ΣAB; cbn in *; subst; cbn.
        unshelve (eapply irrLR, ihcod; [eapply sndtu|]).
        4: replace (SigRedTmEq.nf ru) with (SigRedTmEq.nf ru'); eapply PolyRed.posRed, fstuv.
        1: tea.
        eapply (symLR _).(symRedTm), irrLR, (symLR _).(symRedTm).
        replace (SigRedTmEq.nf ru) with (SigRedTmEq.nf ru').
        eapply snduv.
        Unshelve. all: tea.
    Qed.

  End transΣ.

  Section transId.
  Context (IAB : [Γ ||-Id<l1> A ≅ B]) (IBC : [Γ ||-Id<l2> B ≅ C])
    (ihty: forall l2 C (RBC : [Γ ||-< l2 > IdRedTy.tyR IAB ≅ C]), trans (IdRedTy.tyRed IAB) RBC)
    (* (ihkr: forall Δ (ρ : Δ ≤ Γ) (wfΔ : [|- Δ]) l2 C (RBC : [Δ ||-< l2 > (IdRedTy.tyR IAB)⟨ρ⟩ ≅ C]),
      trans (IdRedTy.tyKripke IAB ρ wfΔ) RBC) *)
    ( eqty: IdRedTy.tyL IBC = IdRedTy.tyR IAB )
    ( eqlhs: IdRedTy.lhsL IBC = IdRedTy.lhsR IAB )
    ( eqrhs: IdRedTy.rhsL IBC = IdRedTy.rhsR IAB ).

  Arguments IdRedTy.outTy _ /.

  Let eqId : IdRedTy.outTy IBC = tId (IdRedTy.tyR IAB) (IdRedTy.lhsR IAB) (IdRedTy.rhsR IAB).
  Proof. cbn; now rewrite eqty, eqlhs, eqrhs. Qed.

  Definition transId : [Γ ||-Id<l1> A ≅ C].
  Proof.
    unshelve econstructor.
    8: exact (IdRedTy.redL IAB).
    5: exact (IdRedTy.redR IBC).
    1: eapply ihty; rewrite <- eqty; eapply IdRedTy.tyRed.
    all: destruct IAB, IBC; cbn in *; subst; tea.
    - now etransitivity.
    - now eapply ihty.
    - now eapply ihty.
    - cbn; constructor.
      + intros ?? ?%(irrLR tyRed) ; eapply (irrLR _ tyRed); now symmetry.
      + intros ??? ?%(irrLR tyRed) ?%(irrLR tyRed); eapply (irrLR _ tyRed); now etransitivity.
  Defined.

  Definition transIdPropEq {t u v} : IdPropEq IAB t u -> IdPropEq IBC u v -> IdPropEq transId t v.
  Proof.
    intros [|?? [?? conv]].
    - intros ruv; inversion ruv as [| ?? [?? whr%convneu_whne] ]; subst.
      2: inversion whr.
      constructor; cbn in *; destruct IAB as [????? rhsR], IBC ; cbn in *; subst; tea.
      2,4: now eapply irrLR.
      + etransitivity; [|tea]; now eapply escapeEq.
      + eapply ihty; [|tea]; tea.
      + unshelve eapply ihty. 1: exact rhsR. all: tea.
    - intros ruv; inversion ruv as [|?? []]; subst.
      1: symmetry in conv; eapply convneu_whne in conv; inversion conv.
      constructor; cbn in *; destruct IAB, IBC; cbn in *; subst; tea.
      constructor; tea.
      1: now eapply ty_conv.
      etransitivity; tea; now eapply convneu_conv.
  Qed.

  Definition transIdRedTmEq {t u v} : [Γ ||-Id<l1> t ≅ u : _ | IAB] -> [Γ ||-Id<l2> u ≅ v : _ | IBC] -> [Γ ||-Id<l1> t ≅ v : _ | transId].
  Proof.
    intros rtu ruv; pose proof (whredtm_det (whredtmR rtu) (whredtmL ruv)).
    destruct rtu, ruv; cbn in *; subst; econstructor.
    + tea.
    + eapply redtmwf_conv; tea; rewrite eqId; symmetry; apply IAB.(IdRedTy.eq).
    + etransitivity; tea; eapply convtm_conv; tea.
      rewrite eqId; symmetry; apply IAB.(IdRedTy.eq).
    + now eapply transIdPropEq.
  Qed.

  Definition transLRId : trans (LRId' IAB) (LRId' IBC).
  Proof. exists (LRId' transId). intros; now eapply transIdRedTmEq. Qed.

  End transId.

End TransitivitySigId.
