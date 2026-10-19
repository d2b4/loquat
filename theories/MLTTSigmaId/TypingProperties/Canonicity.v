(** Canonicity for the natural numbers of D2: every closed
    term of type tNat is convertible to a numeral.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/NormalisationConsequences.v at commit
    9ca549d, its section Canonicity, for the statement. Upstream proves
    it from deep normalisation, which is not adapted here; this proof
    is an induction on reducibility at tNat instead, as in Abel,
    Öhman and Vezzosi, Decidability of Conversion for Type Theory in
    Type Theory, POPL 2018.

    System: MLTTSigmaId. Layer: semantic metatheory.
    Dependencies: LibLogRel.Utils, MLTTSigmaId.Syntax.All,
    MLTTSigmaId.GenericAll, LibLogRel.NotationsLogRel,
    MLTTSigmaId.DeclarativeTyping, MLTTSigmaId.DeclarativeInstances,
    MLTTSigmaId.LogicalRelation, MLTTSigmaId.LogicalRelation.Properties,
    MLTTSigmaId.LogicalRelation.Inversion, MLTTSigmaId.Validity.Validity,
    MLTTSigmaId.Validity.Escape, MLTTSigmaId.Fundamental.Definitions,
    MLTTSigmaId.Fundamental.Fundamental,
    MLTTSigmaId.TypingProperties.DeclarativeBoundaries,
    MLTTSigmaId.TypingProperties.WeakDeclarativeInstance,
    MLTTSigmaId.TypingProperties.Consistency.

    License: MIT. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTSigmaId.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTSigmaId Require Import GenericAll DeclarativeTyping
  DeclarativeInstances LogicalRelation.
From Loquat.MLTTSigmaId.LogicalRelation Require Import Properties Inversion.
From Loquat.MLTTSigmaId.Validity Require Import Validity Escape.
From Loquat.MLTTSigmaId.Fundamental Require Import Definitions Fundamental.
From Loquat.MLTTSigmaId.TypingProperties Require Import DeclarativeBoundaries
  WeakDeclarativeInstance
  Consistency.

Set Printing Primitive Projection Parameters.

Import DeclarativeTypingData WeakDeclarativeTypingProperties
  WeakDeclarativeTypingData.

(** ** Canonicity *)

(** The logical relation is taken at the declarative instance with the
    weak neutral conversion, whose judgments are the declarative ones.
    A closed natural number reducible at tNat is convertible to a
    numeral, by induction on its reducibility; no neutral is typed in
    the empty context. *)

Lemma nat_red_canonicity {t u} : [ε ||-Nat t ≅ u :Nat] ->
  ∑ n : nat, [ε |-[de] t ≅ Nat.iter n tSucc tZero : tNat].
Proof.
  revert t u.
  eapply (NatRedEqInduction (Γ := ε)
    (fun t _ _ => ∑ n : nat, [ε |-[de] t ≅ Nat.iter n tSucc tZero : tNat])
    (fun t _ _ => ∑ n : nat, [ε |-[de] t ≅ Nat.iter n tSucc tZero : tNat])).
  - intros * red _ _ _ [n Hn].
    exists n.
    etransitivity; [|exact Hn].
    now eapply RedConvTeC, red.
  - exists 0; cbn.
    now eapply convtm_zero, wfc_nil.
  - intros * _ [k Hk].
    exists (S k); cbn.
    now constructor.
  - intros * [Hty _ Hne].
    exfalso.
    eapply no_neutral_empty_ctx_closed; [|exact Hty].
    now eapply convneu_whne.
Qed.

(** Every closed natural number is reducible, by the fundamental lemma. *)

Theorem nat_canonicity {t} : [ε |-[de] t : tNat] ->
  ∑ n : nat, [ε |-[de] t ≅ Nat.iter n tSucc tZero : tNat].
Proof.
  intros Hty.
  eapply TermRefl, (Fundamental (ta := de)) in Hty as [?? H%redValidTm].
  pose proof (invLREqL (redValidTy VA) redIdAlg NatType) as [h e].
  rewrite e in H; cbn in H.
  now eapply nat_red_canonicity.
Qed.
