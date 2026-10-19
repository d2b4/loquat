(** Canonicity for the natural numbers of the MLTT core: every closed
    term of type tNat is convertible to a numeral.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/NormalisationConsequences.v at commit
    9ca549d, its section Canonicity, for the statement. Upstream proves
    it from deep normalisation, which is not adapted here; this proof
    is an induction on reducibility at tNat instead, as in Abel,
    Öhman and Vezzosi, Decidability of Conversion for Type Theory in
    Type Theory, POPL 2018.

    System: MLTT. Layer: semantic metatheory.
    Dependencies: LibLogRel.Utils, MLTT.Syntax.All, MLTT.GenericAll,
    LibLogRel.NotationsLogRel, MLTT.DeclarativeTyping,
    MLTT.DeclarativeInstances, MLTT.LogicalRelation,
    MLTT.LogicalRelation.Properties, MLTT.LogicalRelation.Inversion,
    MLTT.Validity.Validity, MLTT.Validity.Escape,
    MLTT.Fundamental.Definitions,
    MLTT.Fundamental.Fundamental,
    MLTT.TypingProperties.DeclarativeBoundaries,
    MLTT.TypingProperties.WeakDeclarativeInstance,
    MLTT.TypingProperties.Consistency.

    License: MIT. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTT.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTT Require Import GenericAll DeclarativeTyping
  DeclarativeInstances LogicalRelation.
From Loquat.MLTT.LogicalRelation Require Import Properties Inversion.
From Loquat.MLTT.Validity Require Import Validity Escape.
From Loquat.MLTT.Fundamental Require Import Definitions Fundamental.
From Loquat.MLTT.TypingProperties Require Import DeclarativeBoundaries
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
