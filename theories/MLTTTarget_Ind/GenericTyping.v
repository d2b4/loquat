(** The generic definitions over any typing instance of D5-Ind: the
    term formers of the generic definitions, the notations of reduction
    to weak-head normal form, and the tactic that turns renamings by
    shifts back into well-formed weakenings: D5's
    (MLTTTarget/GenericTyping.v and GenericTypingRenToWk.v), at this
    system's terms. The formers that the families' types also read
    (Π, λ, application and universes) are given in
    AutoSubst/FamilyInstances.v, which this file exports.

    Source: Adapted from D5's GenericTyping.v and GenericTypingRenToWk.v,
    themselves adapted from LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/GenericTyping.v at commit 9ca549d.

    System: MLTTTarget_Ind. Layer: semantic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTTarget_Ind.Syntax Require Import All.
From Loquat.MLTTTarget_Ind.AutoSubst Require Export FamilyInstances.
From Loquat.LibLogRel Require Import TermFormers RenToWk.
From Loquat.LibLogRel Require Export GenericJudgments WellTypedForms.

(** ** The term formers of the generic definitions *)

(** Each hint gives the former itself, so that the generic definitions,
    once elaborated, mention this system's constructors. *)

#[export] Hint Extern 0 (HasSig _) => exact tSig : typeclass_instances.
#[export] Hint Extern 0 (HasPair _) => exact tPair : typeclass_instances.
#[export] Hint Extern 0 (HasId _) => exact tId : typeclass_instances.
#[export] Hint Extern 0 (HasNat _) => exact tNat : typeclass_instances.
#[export] Hint Extern 0 (HasZero _) => exact tZero : typeclass_instances.
#[export] Hint Extern 0 (HasSucc _) => exact tSucc : typeclass_instances.
#[export] Hint Extern 0 (HasEmpty _) => exact tEmpty : typeclass_instances.
#[export] Hint Extern 0 (HasFst _) => exact tFst : typeclass_instances.
#[export] Hint Extern 0 (HasSnd _) => exact tSnd : typeclass_instances.
#[export] Hint Extern 0 (HasRefl _) => exact tRefl : typeclass_instances.
#[export] Hint Extern 0 (HasRel _) => exact tRel : typeclass_instances.
#[export] Hint Extern 0 (HasNatElim _) => exact tNatElim : typeclass_instances.
#[export] Hint Extern 0 (HasEmptyElim _) => exact tEmptyElim : typeclass_instances.
#[export] Hint Extern 0 (HasIdElim _) => exact tIdElim : typeclass_instances.

Notation "[ Γ |- A ↘ ]" := (TypeRedWhnf isType Γ A) (only parsing) : typing_scope.
Notation "[ Γ |-[ ta  ] A ↘ ]" := (TypeRedWhnf (ta := ta) isType Γ A) : typing_scope.
Notation "[ Γ |- t ↘ A ]" := (TermRedWhnf whnf Γ A t) (only parsing ): typing_scope.
Notation "[ Γ |-[ ta  ] t ↘ A ]" := (TermRedWhnf (ta := ta) whnf Γ A t) : typing_scope.

(** ** Renamings by shifts as well-formed weakenings *)

(** LibLogRel.RenToWk's tactic, at this system's renaming and lifting
    of renamings. *)
Ltac renToWk := renToWk_with ren_term upRen_term_term.
