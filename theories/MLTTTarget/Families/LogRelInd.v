(** The reducible types of an inductive family, for the case of
    families in the logical relation of D5-Ind, generic over the terms,
    in the form of D5's cases: the data [IndRedTy], both types reducing
    to a family's former at the same declaration of the signature; and
    the premises [IndRedAdequate] that the family's case asks of the
    relations it takes as arguments, one for each entry of the index
    telescope, of each constructor's non-recursive arguments and of
    each infinitary recursive argument's domain, Kripke and at every
    two related prefixes: that each is the relation of its entry's two
    instances, at a reducibility relation [L], and that the family's
    indices, the constructors' return indices and the recursive
    arguments' indices are related at the index telescope's. The term
    relation needs no other type's meaning, since no argument type
    depends on a recursive argument.

    Source: Written here, following LibLogRel's IdRedTy
    (LibLogRel/LogRelIdProp.v) and the premises of the cases LRPi and
    LRId of D5's LogicalRelation/Definition/Def.v, both adapted from
    LogRel-Coq at commit 9ca549d, and the case LRInd of the scratch
    Model.v of the experiment "Inductive families on a small system"
    (docs/experiments/inductive-families.md, its batch 3) for what the
    family's case carries, made Kripke (docs/plans/d5-families.md, part
    (i4b)).

    System: MLTTTarget (row D5-Ind). Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import List.
From Loquat.LibLogRel Require Import JudgmentNotations GenericJudgments LogRelPreludeProp.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws WellWeakening.
From Loquat.MLTTTarget.Families Require Import Schema LogRelTele.

Section Ind.

Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {RLaws : RenamingLaws term} {Ind : HasInd term}
  `{ta : tag} `{!WfContext term ta} `{!WfType term ta} `{!RedType term ta}
  `{!ConvType term ta} (Σ : fsig term).

(** [A] and [B] reduce in [Γ] to convertible formers of the same
    family of the signature [Σ]. *)
Record IndRedTy (Γ : list term) (A B : term) : Set := {
  IndRedTy_dec : nat ;
  IndRedTy_decl : decl term ;
  IndRedTy_lookup : nth_error Σ IndRedTy_dec = Some IndRedTy_decl ;
  IndRedTy_parsL : list term ;
  IndRedTy_parsR : list term ;
  IndRedTy_idxL : list term ;
  IndRedTy_idxR : list term ;
  IndRedTy_redL : [Γ |- A :⤳*: Ind IndRedTy_dec IndRedTy_parsL IndRedTy_idxL] ;
  IndRedTy_redR : [Γ |- B :⤳*: Ind IndRedTy_dec IndRedTy_parsR IndRedTy_idxR] ;
  IndRedTy_eq : [Γ |- Ind IndRedTy_dec IndRedTy_parsL IndRedTy_idxL ≅
    Ind IndRedTy_dec IndRedTy_parsR IndRedTy_idxR] ;
}.

Arguments IndRedTy_dec {_ _ _} _.
Arguments IndRedTy_decl {_ _ _} _.
Arguments IndRedTy_parsL {_ _ _} _.
Arguments IndRedTy_parsR {_ _ _} _.
Arguments IndRedTy_idxL {_ _ _} _.
Arguments IndRedTy_idxR {_ _ _} _.

(** The family's former on the left. *)
Definition IndRedTy_outTy {Γ A B} (IA : IndRedTy Γ A B) : term :=
  Ind (IndRedTy_dec IA) (IndRedTy_parsL IA) (IndRedTy_idxL IA).

(** The instantiation of a declaration's telescopes, in [Δ], by the
    parameters [ps] of [Γ] weakened by [ρ], then the terms [xs] of
    [Δ]. *)
Definition inst_at {Γ Δ : list term} (ρ : Δ ≤ Γ) (ps xs : list term) : nat -> term :=
  inst (map (ren1 ρ) ps ++ xs).

(** [inst_at] at parameters headed by the motive. *)
Lemma inst_at_cons {Γ Δ : list term} (ρ : Δ ≤ Γ) P ps xs :
  inst_at ρ (P :: ps) xs = inst (ren1 ρ P :: map (ren1 ρ) ps ++ xs).
Proof. reflexivity. Qed.

Section Adequate.

Variables (Γ : list term) (A B : term) (IA : IndRedTy Γ A B).

Let D := (IndRedTy_decl IA).
Let psL := (IndRedTy_parsL IA).
Let psR := (IndRedTy_parsR IA).

(** The relations the family's case takes: [RI] for the index
    telescope, [RA k] for the non-recursive arguments of the
    constructor [k], and [RD k r] for the domain of its [r]-th
    recursive argument, at its non-recursive arguments. *)
Variables (RI : TeleRel Γ) (RA : nat -> TeleRel Γ) (RD : nat -> nat -> TeleRel Γ).

(** [IndRedAdequate L]: the premises of the family's case at the
    reducibility relation [L]. *)
Record IndRedAdequate (L : RedRel term) : Prop := {
  idxRed Δ (ρ : Δ ≤ Γ) is is' T : [ |- Δ ] -> PreRel RI ρ is is' ->
    nth_error (d_idx D) (length is) = Some T ->
    L Δ (subst1 (inst_at ρ psL is) T) (subst1 (inst_at ρ psR is') T) (RI Δ ρ is is') ;
  argRed k c Δ (ρ : Δ ≤ Γ) xs xs' T : nth_error (d_ctors D) k = Some c ->
    [ |- Δ ] -> PreRel (RA k) ρ xs xs' ->
    nth_error (c_args c) (length xs) = Some T ->
    L Δ (subst1 (inst_at ρ psL xs) T) (subst1 (inst_at ρ psR xs') T) (RA k Δ ρ xs xs') ;
  domRed k c r T ix Δ (ρ : Δ ≤ Γ) xs xs' : nth_error (d_ctors D) k = Some c ->
    nth_error (c_recs c) r = Some (Some T, ix) ->
    [ |- Δ ] -> PreRel (RA k) ρ xs xs' -> length xs = length (c_args c) ->
    L Δ (subst1 (inst_at ρ psL xs) T) (subst1 (inst_at ρ psR xs') T) (RD k r Δ ρ xs xs') ;
  idxRel : PreRel RI wk_id (IndRedTy_idxL IA) (IndRedTy_idxR IA) ;
  retRel k c Δ (ρ : Δ ≤ Γ) xs xs' : nth_error (d_ctors D) k = Some c ->
    [ |- Δ ] -> PreRel (RA k) ρ xs xs' -> length xs = length (c_args c) ->
    PreRel RI ρ (map (subst1 (inst_at ρ psL xs)) (c_ret c))
      (map (subst1 (inst_at ρ psR xs')) (c_ret c)) ;
  finIdxRel k c r ix Δ (ρ : Δ ≤ Γ) xs xs' : nth_error (d_ctors D) k = Some c ->
    nth_error (c_recs c) r = Some (None, ix) ->
    [ |- Δ ] -> PreRel (RA k) ρ xs xs' -> length xs = length (c_args c) ->
    PreRel RI ρ (map (subst1 (inst_at ρ psL xs)) ix) (map (subst1 (inst_at ρ psR xs')) ix) ;
  infIdxRel k c r T ix Δ (ρ : Δ ≤ Γ) xs xs' a a' : nth_error (d_ctors D) k = Some c ->
    nth_error (c_recs c) r = Some (Some T, ix) ->
    [ |- Δ ] -> PreRel (RA k) ρ xs xs' -> length xs = length (c_args c) ->
    RD k r Δ ρ xs xs' a a' ->
    PreRel RI ρ (map (subst1 (inst_at ρ psL (xs ++ a :: nil))) ix)
      (map (subst1 (inst_at ρ psR (xs' ++ a' :: nil))) ix) ;
}.

End Adequate.

End Ind.

Arguments IndRedTy_dec {_ _ _ _ _ _ _ _ _ _} _.
Arguments IndRedTy_decl {_ _ _ _ _ _ _ _ _ _} _.
Arguments IndRedTy_parsL {_ _ _ _ _ _ _ _ _ _} _.
Arguments IndRedTy_parsR {_ _ _ _ _ _ _ _ _ _} _.
Arguments IndRedTy_idxL {_ _ _ _ _ _ _ _ _ _} _.
Arguments IndRedTy_idxR {_ _ _ _ _ _ _ _ _ _} _.
Arguments IndRedTy_outTy {_ _ _ _ _ _ _ _ _ _} _.
Arguments IndRedAdequate {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _} IA RI RA RD L.
