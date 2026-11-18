(** Rebundled forms of the logical relation of D2-W that hide the
    separation of data and adequacy, for Π, Σ and identity types, and
    access to weak-head normal forms.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Helper.v at commit 9ca549d. The
    rebundled records PolyRed and ParamRedTy, PiRedTy, SigRedTy, LRPi'
    and LRSig' are generic over the terms and come from
    LibLogRel.LogRelHelper, which this file re-exports, and so do the
    record IdRedTy, with IdRedTmEq, IdPropEq and LRId', from
    LibLogRel.LogRelHelperId, which this file also re-exports. The access to
    weak-head normal forms of the reducibility of Π, Σ and identity
    types is generic too and comes from LibLogRel.LogRelWhRedTyHelper,
    which this file re-exports, and that of terms at them and at the
    natural numbers comes from LibLogRel.LogRelWhRedTmHelper, which
    this file also re-exports and whose facts of weak-head normal
    terms, the instance WhTermLaws_term, are given here, with the laws
    of its term formers of LibLogRel.TermFormerLaws,
    TermFormerLaws_term, which this file re-exports; that for terms
    at the universe, URedTmEqWhRedRel, is in LibLogRel.LogRelWhRedTm.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll.
From Loquat.LibLogRel Require Import LogRelPoly.
From Loquat.MLTTSigmaId_WeakJ.LogicalRelation.Definition Require Import Def.
From Loquat.LibLogRel Require Export LogRelHelper LogRelWhRedTyHelper
  LogRelWhRedTmHelper TermFormerLaws LogRelHelperId.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.

(** The facts of this system's weak-head normal terms that the access
    to weak-head normal forms of LibLogRel.LogRelWhRedTmHelper uses. *)
#[export] Instance WhTermLaws_term : WhTermLaws whnf :=
  {| whnf_Lam _ _ := whnf_tLambda ; whnf_Zero := whnf_tZero ;
     whnf_Succ _ := whnf_tSucc ; whnf_Pair _ _ _ _ := whnf_tPair ;
     whnf_Refl _ _ := whnf_tRefl |}.

(** The laws of this system's term formers that the proof of
    transitivity of LibLogRel.LogRelTransitivity uses. *)
#[export] Instance TermFormerLaws_term : TermFormerLaws whne.
Proof.
  constructor.
  - intros h; inversion h.
  - intros n h; inversion h.
  - intros A x h; inversion h.
  - intros n e; discriminate e.
  - intros n n' e; now injection e.
  - intros A A' x x' e; injection e; intros -> ->; split; reflexivity.
  - intros A A' B B' e; injection e; intros -> ->; split; reflexivity.
  - intros A A' B B' e; injection e; intros -> ->; split; reflexivity.
  - intros A A' x x' y y' e; injection e; intros -> -> ->; repeat split.
Qed.

Notation "[ Γ ||-Π t ≅ u : A | ΠA ]" := (LogRelPi.PiRedTmEq.PiRedTmEq (term := term) (Prod := tProd) (Lam := tLambda)
  (App := tApp) (Γ:=Γ) (A:=A) t u (ParamRedTy.toPack ΠA)).
Notation "[ Γ ||-Σ t ≅ u : A | ΣA ]" := (LogRelSig.SigRedTmEq.SigRedTmEq (term := term) (Sig := tSig)
  (Pair := tPair) (Fst := tFst) (Snd := tSnd) (Γ:=Γ) (A:=A) t u (ParamRedTy.toPack ΣA)).

Module PiRedTy.
  Include ParamRedTyPack.
End PiRedTy.

Module SigRedTy.
  Include ParamRedTyPack.
End SigRedTy.

Module IdRedTy.

  Definition outTy `{GenericTypingProperties} {l Γ A B} (IA : IdRedTy Γ l A B) := IdRedTyPack.outTy (IdRedTy.toPack IA).

End IdRedTy.

Arguments IdRedTy.outTy _ /.
