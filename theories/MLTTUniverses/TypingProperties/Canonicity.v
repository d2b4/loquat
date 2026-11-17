(** Canonicity for D3's natural numbers: every closed term of type ℕ
    is convertible to a numeral. D3's logical relation is in [Prop], so
    the conversion comes out under [inhabited], and the numeral under
    [exists] where LogRel-Coq's [nat_canonicity] gives it by [∑].

    Source: Written here, following MLTTSigmaId.TypingProperties.Canonicity,
    itself written after the logical relation of LogRel-Coq (Adjedj,
    Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à la Coq,
    CPP 2024) at commit 9ca549d: a closed term reducible at ℕ is
    convertible to a numeral, by induction on its reducibility, and
    every closed term of ℕ is reducible by the fundamental lemma. The
    induction is LibLogRel's ConsistencyProp since 2026-11-16, generic
    over the terms.

    System: MLTTUniverses. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTUniverses.Syntax Require Import All.
From Loquat.MLTTUniverses Require Import GenericAll DeclarativeTyping
  DeclarativeInstances.
From Loquat.MLTTUniverses.TypingProperties Require Import
  DeclarativeBoundaries WeakDeclarativeInstance Consistency.
From Loquat.MLTTUniverses.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTUniverses.LogicalRelation Require Import Inversion.
From Loquat.MLTTUniverses.Validity Require Import Validity Escape.
From Loquat.MLTTUniverses.Fundamental Require Import Definitions Fundamental.
From Loquat.LibLogRel Require ConsistencyProp.

Import DeclarativeTypingData WeakDeclarativeTypingProperties
  WeakDeclarativeTypingData.

(** The library's hypotheses at the declarative rules: no neutral is
    typed in the empty context, and a reduction gives a conversion. *)
Local Notation no_neu :=
  (fun _ _ _ hty hne => no_neutral_empty_ctx (convneu_whne hne) hty).
Local Notation Canon X := (X no_neu wfc_nil (fun _ _ h => RedConvTeC h)).

(** A closed natural number reducible at ℕ is convertible to a numeral,
    by induction on its reducibility; no neutral is typed in the empty
    context. *)
Lemma nat_red_canonicity {t u} : NatRedTmEq ε t u ->
  exists n : nat, inhabited ([ε |-[ de ] t ≅ Nat.iter n tSucc tZero : tNat]).
Proof. exact (Canon ConsistencyProp.nat_red_canonicity_prop). Qed.

(** Every closed natural number is reducible, by the fundamental
    lemma. *)
Theorem nat_canonicity {t} : [ε |-[ de ] t : tNat] ->
  exists n : nat, inhabited ([ε |-[ de ] t ≅ Nat.iter n tSucc tZero : tNat]).
Proof.
  apply (Canon ConsistencyProp.nat_canonicity_prop); intros u h.
  destruct (Fundamental (H := DeclarativeTypingProperties))
    as (_ & _ & hfund & _ & _).
  destruct (hfund _ _ _ h) as [l hv].
  destruct (VTmEq_RedTmEq hv) as [R [hR hu]].
  apply LogRel_nat_inv in hR; exact (proj1 (hR _ _) hu).
Qed.
