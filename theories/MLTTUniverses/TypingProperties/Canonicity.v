(** Canonicity for D3's natural numbers: every closed term of type ℕ
    is convertible to a numeral. D3's logical relation is in [Prop], so
    the conversion comes out under [inhabited].

    Source: Written here, following MLTTSigmaId.TypingProperties.Canonicity,
    itself written after the logical relation of LogRel-Coq (Adjedj,
    Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à la Coq,
    CPP 2024) at commit 9ca549d: a closed term reducible at ℕ is
    convertible to a numeral, by induction on its reducibility, and
    every closed term of ℕ is reducible by the fundamental lemma.

    System: MLTTUniverses. Layer: semantic metatheory.
    Dependencies: MLTTUniverses.Syntax.All, MLTTUniverses.GenericAll,
    MLTTUniverses.DeclarativeTyping, MLTTUniverses.DeclarativeInstances,
    MLTTUniverses.TypingProperties.DeclarativeBoundaries,
    MLTTUniverses.TypingProperties.WeakDeclarativeInstance,
    MLTTUniverses.TypingProperties.Consistency,
    MLTTUniverses.LogicalRelation.Definition.Def,
    MLTTUniverses.LogicalRelation.Inversion,
    MLTTUniverses.Validity.Validity, MLTTUniverses.Validity.Escape,
    MLTTUniverses.Fundamental.Definitions,
    MLTTUniverses.Fundamental.Fundamental, Stdlib.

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

Import DeclarativeTypingData WeakDeclarativeTypingProperties
  WeakDeclarativeTypingData.

(** A closed natural number reducible at ℕ is convertible to a numeral,
    by induction on its reducibility; no neutral is typed in the empty
    context. *)
Lemma nat_red_canonicity {t u} : NatRedTmEq ε t u ->
  exists n : nat, inhabited ([ε |-[ de ] t ≅ Nat.iter n tSucc tZero : tNat]).
Proof.
  revert t u.
  apply (NatRedTmEq_mut_ind ε
    (fun t _ _ => exists n : nat,
      inhabited ([ε |-[ de ] t ≅ Nat.iter n tSucc tZero : tNat]))
    (fun t _ _ => exists n : nat,
      inhabited ([ε |-[ de ] t ≅ Nat.iter n tSucc tZero : tNat]))).
  - intros * red _ _ _ [n [Hn]]; exists n; constructor.
    etransitivity; [|exact Hn]; exact (RedConvTeC (tmr_wf_red red)).
  - exists 0; constructor; cbn; now eapply convtm_zero, wfc_nil.
  - intros * _ [k [Hk]]; exists (S k); constructor; cbn; now constructor.
  - intros * hty _ hne; exfalso.
    exact (no_neutral_empty_ctx (convneu_whne hne) hty).
Qed.

(** Every closed natural number is reducible, by the fundamental
    lemma. *)
Theorem nat_canonicity {t} : [ε |-[ de ] t : tNat] ->
  exists n : nat, inhabited ([ε |-[ de ] t ≅ Nat.iter n tSucc tZero : tNat]).
Proof.
  intros h.
  destruct (Fundamental (H := DeclarativeTypingProperties))
    as (_ & _ & hfund & _ & _).
  destruct (hfund _ _ _ h) as [l hv].
  destruct (VTmEq_RedTmEq hv) as [R [hR ht]].
  apply LogRel_nat_inv in hR; apply hR in ht.
  exact (nat_red_canonicity ht).
Qed.
