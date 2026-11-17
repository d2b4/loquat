(** The reducible types of an inductive family, for the case of
    families in the logical relation of D5-Ind, generic over the terms:
    both types reduce to a family's former, at the same declaration of
    the signature, with parameters related at the parameter telescope
    and indices at the index telescope; and the record carries, in
    every weaker context, the reducibility of every type the family's
    constructors mention, at every related prefix: the index telescope,
    each constructor's non-recursive arguments, and each infinitary
    recursive argument's domain after them; with the return indices and
    the recursive arguments' indices related at related arguments. The
    term relation, which (i4c) defines over this record, needs no other
    type's meaning, since no argument type depends on a recursive
    argument.

    Source: Written here, following LibLogRel's IdRedTyPack and
    IdRedTyAdequate (LibLogRel/LogRelId.v, adapted from LogRel-Coq at
    commit 9ca549d) for the form of a record of reducible types with
    its adequacy, and the case LRInd of the scratch Model.v of the
    experiment "Inductive families on a small system"
    (docs/experiments/inductive-families.md, its batch 4) for what the
    family's case carries, made Kripke with the telescopes of
    Families/LogRelTele.v (docs/plans/d5-families.md, part (i4b)).

    System: MLTTTarget (row D5-Ind). Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibLogRel Require Import JudgmentNotations GenericJudgments LogRelPrelude.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws RawWeakening WellWeakening.
From Loquat.MLTTTarget.Families Require Import Schema LogRelTele.
Import UnscopedNotations.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.

Module IndRedTyPack.

Section Pack.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {Ind : HasInd term}
  `{ta : tag} `{!WfContext term ta} `{!WfType term ta} `{!RedType term ta}
  `{!ConvType term ta} (Σ : fsig term).

(** The outer substitution of a declaration's telescopes at the
    parameters [ps] of [Γ], weakened by [ρ]. *)
Definition at_pars {Γ Δ : list term} (ρ : Δ ≤ Γ) (ps : list term) : nat -> term :=
  inst ps >> ren1 ρ.

(** The instantiation of a constructor's later types by the parameters
    [ps] of [Γ], weakened by [ρ], and the arguments [xs] of [Δ]. *)
Definition inst_at {Γ Δ : list term} (ρ : Δ ≤ Γ) (ps xs : list term) : nat -> term :=
  inst (map (ren1 ρ) ps ++ xs).

(** [IndRedTyPack Σ Γ A B]: [A] and [B] are reducible in [Γ] as the same
    family of the signature [Σ]. *)
Record IndRedTyPack@{i j} {Γ : list term} {A B : term} : Type@{j} := {
  wfc : [ |- Γ ] ;
  dec : nat ;
  decl : Schema.decl term ;
  lookup : nth_error Σ dec = Some decl ;
  parsL : list term ;
  parsR : list term ;
  idxL : list term ;
  idxR : list term ;
  redL : [ Γ |- A :⤳*: Ind dec parsL idxL ] ;
  redR : [ Γ |- B :⤳*: Ind dec parsR idxR ] ;
  eq : [ Γ |- Ind dec parsL idxL ≅ Ind dec parsR idxR ] ;
  parRed : TeleRedPack@{i j} Γ ids ids (d_pars decl) (d_pars decl) ;
  parRel : TeleRedEq Γ wfc _ _ _ _ parRed parsL parsR ;
  idxRed {Δ} (ρ : Δ ≤ Γ) : [ |- Δ ] ->
    TeleRedPack@{i j} Δ (at_pars ρ parsL) (at_pars ρ parsR) (d_idx decl) (d_idx decl) ;
  idxRel : TeleRedEq Γ wfc _ _ _ _ (idxRed wk_id wfc) idxL idxR ;
  argRed {k c} : nth_error (d_ctors decl) k = Some c ->
    forall {Δ} (ρ : Δ ≤ Γ), [ |- Δ ] ->
    TeleRedPack@{i j} Δ (at_pars ρ parsL) (at_pars ρ parsR) (c_args c) (c_args c) ;
  domRed {k c r A0 ix} (hc : nth_error (d_ctors decl) k = Some c) :
    nth_error (c_recs c) r = Some (Some A0, ix) ->
    forall {Δ} (ρ : Δ ≤ Γ), [ |- Δ ] ->
    TeleRedPack@{i j} Δ (at_pars ρ parsL) (at_pars ρ parsR)
      (c_args c ++ A0 :: nil) (c_args c ++ A0 :: nil) ;
  retRel {k c} (hc : nth_error (d_ctors decl) k = Some c) {Δ} (ρ : Δ ≤ Γ) (h : [ |- Δ ]) xs xs' :
    TeleRedEq Δ h _ _ _ _ (argRed hc ρ h) xs xs' ->
    TeleRedEq Δ h _ _ _ _ (idxRed ρ h)
      (map (subst1 (inst_at ρ parsL xs)) (c_ret c))
      (map (subst1 (inst_at ρ parsR xs')) (c_ret c)) ;
  finIdxRel {k c r ix} (hc : nth_error (d_ctors decl) k = Some c) :
    nth_error (c_recs c) r = Some (None, ix) ->
    forall {Δ} (ρ : Δ ≤ Γ) (h : [ |- Δ ]) xs xs',
    TeleRedEq Δ h _ _ _ _ (argRed hc ρ h) xs xs' ->
    TeleRedEq Δ h _ _ _ _ (idxRed ρ h)
      (map (subst1 (inst_at ρ parsL xs)) ix) (map (subst1 (inst_at ρ parsR xs')) ix) ;
  infIdxRel {k c r A0 ix} (hc : nth_error (d_ctors decl) k = Some c)
    (hr : nth_error (c_recs c) r = Some (Some A0, ix)) :
    forall {Δ} (ρ : Δ ≤ Γ) (h : [ |- Δ ]) xs xs',
    TeleRedEq Δ h _ _ _ _ (domRed hc hr ρ h) xs xs' ->
    TeleRedEq Δ h _ _ _ _ (idxRed ρ h)
      (map (subst1 (inst_at ρ parsL xs)) ix) (map (subst1 (inst_at ρ parsR xs')) ix) ;
}.

(** Every pack the record carries is adequate to the relation [R]. *)
Record IndRedTyAdequate@{i j k}
  (R : list term -> term -> term -> (term -> term -> Type@{i}) -> Type@{k})
  {Γ A B} (IA : IndRedTyPack@{i j} (Γ := Γ) (A := A) (B := B)) : Type@{k} := {
  parAd : TeleRedAdequate R Γ _ _ _ _ IA.(parRed) ;
  idxAd {Δ} (ρ : Δ ≤ Γ) (h : [ |- Δ ]) : TeleRedAdequate R Δ _ _ _ _ (IA.(idxRed) ρ h) ;
  argAd {k c} (hc : nth_error (d_ctors IA.(decl)) k = Some c) {Δ} (ρ : Δ ≤ Γ) (h : [ |- Δ ]) :
    TeleRedAdequate R Δ _ _ _ _ (IA.(argRed) hc ρ h) ;
  domAd {k c r A0 ix} (hc : nth_error (d_ctors IA.(decl)) k = Some c)
    (hr : nth_error (c_recs c) r = Some (Some A0, ix)) {Δ} (ρ : Δ ≤ Γ) (h : [ |- Δ ]) :
    TeleRedAdequate R Δ _ _ _ _ (IA.(domRed) hc hr ρ h) ;
}.

(** The family's former that the left type reduces to. *)
Definition outTy {Γ A B} (IA : IndRedTyPack (Γ := Γ) (A := A) (B := B)) : term :=
  Ind IA.(dec) IA.(parsL) IA.(idxL).

(** The parameters and indices have their telescopes' lengths. *)
Lemma parsL_length {Γ A B} (IA : IndRedTyPack (Γ := Γ) (A := A) (B := B)) :
  length IA.(parsL) = length (d_pars IA.(decl)).
Proof. exact (proj1 (TeleRedEq_length _ _ _ _ _ _ _ _ _ IA.(parRel))). Qed.

Lemma idxL_length {Γ A B} (IA : IndRedTyPack (Γ := Γ) (A := A) (B := B)) :
  length IA.(idxL) = length (d_idx IA.(decl)).
Proof. exact (proj1 (TeleRedEq_length _ _ _ _ _ _ _ _ _ IA.(idxRel))). Qed.

End Pack.

End IndRedTyPack.
