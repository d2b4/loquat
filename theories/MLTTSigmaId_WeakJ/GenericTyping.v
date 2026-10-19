(** The generic definitions over any typing instance of D2-W:
    the term formers of the generic definitions, and the notations of
    reduction to weak-head normal form. The judgments bundled with
    their side conditions or their weak-head normal form, reduction at
    a class, well-typed substitutions, context conversion and typing
    and conversion at a class are generic over the terms and come from
    LibLogRel.GenericJudgments, and the well-typed functions and pairs
    in weak-head normal form from LibLogRel.WellTypedForms; this file
    re-exports both and gives the term formers they take as instances
    of LibLogRel.TermFormers.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/GenericTyping.v at commit 9ca549d; the rest of that file is
    in the other MLTTSigmaId_WeakJ.Generic files.

    System: MLTTSigmaId_WeakJ. Layer: semantic metatheory.
    Dependencies: LibLogRel.GenericJudgments, LibLogRel.TermFormers,
    LibLogRel.WellTypedForms, MLTTSigmaId_WeakJ.Syntax.All, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses ssrbool.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.LibLogRel Require Import TermFormers.
From Loquat.LibLogRel Require Export GenericJudgments WellTypedForms.

(** In order to factor the work, the logical relation is defined over a generic
notion of typing (and conversion),
and its properties are established given abstract properties
of this generic notion. This way, we can instantiate the logical relation multiple
times with different instances of this abstract notion of typing, gathering more
and more properties. *)

(**
More precisely, an instance consists of giving notions of
- context well-formation [|- Γ]
- type well-formation [Γ |- A]
- term well-formation [Γ |- t : A]
- convertibility of types [Γ |- A ≅ B]
- convertibility of terms [Γ |- t ≅ u : A]
- neutral convertibility of terms [Γ |- m ~ n : A]
- (multi-step, weak-head) reduction of types [Γ |- A ⤳* B]
- (multi-step, weak-head) reduction of terms [Γ |- t ⤳* u : A]
*)

(** ** The term formers of the generic definitions *)

(** Each hint gives the former itself, so that the generic definitions,
    once elaborated, mention this system's constructors. *)

#[export] Hint Extern 0 (HasU _) => exact U : typeclass_instances.
#[export] Hint Extern 0 (HasIsType _) => exact isType : typeclass_instances.
#[export] Hint Extern 0 (HasProd _) => exact tProd : typeclass_instances.
#[export] Hint Extern 0 (HasLam _) => exact tLambda : typeclass_instances.
#[export] Hint Extern 0 (HasApp _) => exact tApp : typeclass_instances.
#[export] Hint Extern 0 (HasNat _) => exact tNat : typeclass_instances.
#[export] Hint Extern 0 (HasZero _) => exact tZero : typeclass_instances.
#[export] Hint Extern 0 (HasSucc _) => exact tSucc : typeclass_instances.
#[export] Hint Extern 0 (HasEmpty _) => exact tEmpty : typeclass_instances.
#[export] Hint Extern 0 (HasSig _) => exact tSig : typeclass_instances.
#[export] Hint Extern 0 (HasPair _) => exact tPair : typeclass_instances.
#[export] Hint Extern 0 (HasFst _) => exact tFst : typeclass_instances.
#[export] Hint Extern 0 (HasSnd _) => exact tSnd : typeclass_instances.
#[export] Hint Extern 0 (HasId _) => exact tId : typeclass_instances.
#[export] Hint Extern 0 (HasRefl _) => exact tRefl : typeclass_instances.
#[export] Hint Extern 0 (HasRel _) => exact tRel : typeclass_instances.
#[export] Hint Extern 0 (HasNatElim _) => exact tNatElim : typeclass_instances.
#[export] Hint Extern 0 (HasEmptyElim _) => exact tEmptyElim : typeclass_instances.
#[export] Hint Extern 0 (HasIdElim _) => exact tIdElim : typeclass_instances.

Notation "[ Γ |- A ↘ ]" := (TypeRedWhnf isType Γ A) (only parsing) : typing_scope.
Notation "[ Γ |-[ ta  ] A ↘ ]" := (TypeRedWhnf (ta := ta) isType Γ A) : typing_scope.
Notation "[ Γ |- t ↘ A ]" := (TermRedWhnf whnf Γ A t) (only parsing ): typing_scope.
Notation "[ Γ |-[ ta  ] t ↘ A ]" := (TermRedWhnf (ta := ta) whnf Γ A t) : typing_scope.

