(** D5's logical relation: a reducibility relation in [Prop] for each
    level [l], with cases for the universes below [l], neutral types,
    dependent products and sums, natural numbers, the empty type,
    identity types, the unit type, booleans and binary sums, each
    holding up to equivalence of its term relation; and the relations
    of all levels, by structural recursion on [l] (LR, LogRelBelow,
    LogRel). Each case takes the term relation it
    relates its types with as an argument, so that the universe case
    at level [l] quantifies over the relations of the levels below
    inside [Prop], without a larger Rocq universe.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Def.v at commit 9ca549d, its
    inductive LR over the relation of the lower levels and the
    relations LogRelRec and LogRel, with natural numbers as levels and
    the reducibility packs of the components replaced by their term
    relations; and McTT (Jang, Gaulin, Hu and Pientka,
    McTT: A Verified Kernel for a Proof Assistant, ICFP 2025), file
    theories/Core/Semantic/PER/Definitions.v at commit 2643df3, whose
    per_univ_elem_core takes the term relation of each case as an
    argument up to equivalence, and whose per_univ_elem recurs on the
    level, here structurally rather than by well-founded recursion.
    The relation is D3's MLTTUniverses.LogicalRelation.Definition.Def,
    with the cases of unit, booleans and sums written here.

    The data and term relations of the cases (RedRel, URedTy,
    URedTmEq, neRedTy, PiRedTmEq, SigRedTmEq, NatRedTmEq,
    EmptyRedTmEq, IdRedTy, IdRedTmEq and their parts) are generic over
    the terms and come from LibLogRel's modules LogRelPreludeProp,
    LogRelUniverseProp, LogRelNeutralProp, LogRelPiProp, LogRelSigProp,
    LogRelNatProp, LogRelEmptyProp and LogRelIdProp, which follow
    LogRel-Coq's files theories/LogicalRelation/Definition/Prelude.v,
    Universe.v, Ne.v, Poly.v, Pi.v, Sig.v, Nat.v, Empty.v and Id.v at
    commit 9ca549d; this file re-exports them and names them for this
    system's terms.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import RelationClasses Arith Lia.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.LibLogRel Require Import NotationsLogRel.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.LibLogRel Require Export LogRelPreludeProp LogRelUniverseProp
  LogRelNeutralProp LogRelPiProp LogRelSigProp LogRelNatProp LogRelEmptyProp
  LogRelIdProp.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Export Unit Bool Sum.

(** ** The cases' data, named for this system's terms *)

(** The data and term relations of the cases are generic over the
    terms and come from the LibLogRel modules exported above; they are
    named here at this system's formers. *)

Notation RedRel := (LogRelPreludeProp.RedRel term).
Notation URedTy := (LogRelUniverseProp.URedTy (term := term) (U := tSort)).
Notation URedTm := (LogRelUniverseProp.URedTm (term := term) (U := tSort) (isCode := isCode)).
Notation UCodeEq := (LogRelUniverseProp.UCodeEq (term := term) (U := tSort) (isCode := isCode)).
Notation URedTmEq :=
  (LogRelUniverseProp.URedTmEq (term := term) (U := tSort) (isCode := isCode) (El := tEl)).
Notation URedTmEq_code :=
  (LogRelUniverseProp.URedTmEq_code (term := term) (U := tSort) (isCode := isCode) (El := tEl)).
Notation neRedTy :=
  (LogRelNeutralProp.neRedTy (term := term) (El := tEl) (isLift := isLift) (U := tSort)).
Notation neRedTmEq := (LogRelNeutralProp.neRedTmEq (term := term)).
Notation neRedTy_ty :=
  (LogRelNeutralProp.neRedTy_ty (term := term) (El := tEl) (isLift := isLift) (U := tSort)).
Notation isLRFun := (LogRelPiProp.isLRFunProp (term := term) (Lam := tLambda)).
Notation PiRedTmEq := (LogRelPiProp.PiRedTmEq (term := term) (Lam := tLambda) (App := tApp)).
Notation isLRPair := (LogRelSigProp.isLRPairProp (term := term) (Pair := tPair)).
Notation SigRedTmEq :=
  (LogRelSigProp.SigRedTmEq (term := term) (Pair := tPair) (Fst := tFst) (Snd := tSnd)).
Notation NatRedTy := (LogRelNatProp.NatRedTy (term := term) (Nat := tNat)).
Notation NatRedTmEq :=
  (LogRelNatProp.NatRedTmEq (term := term) (Nat := tNat) (Zero := tZero) (Succ := tSucc)).
Notation NatPropEq :=
  (LogRelNatProp.NatPropEq (term := term) (Nat := tNat) (Zero := tZero) (Succ := tSucc)).
Notation EmptyRedTy := (LogRelEmptyProp.EmptyRedTy (term := term) (Empty := tEmpty)).
Notation EmptyRedTmEq := (LogRelEmptyProp.EmptyRedTmEq (term := term) (Empty := tEmpty)).
Notation IdRedTy := (LogRelIdProp.IdRedTy (term := term) (Id := tId)).
Notation Build_IdRedTy := (LogRelIdProp.Build_IdRedTy (term := term) (Id := tId)).
Notation IdPropEq := (LogRelIdProp.IdPropEq (term := term) (Id := tId) (Refl := tRefl)).
Notation IdRedTmEq := (LogRelIdProp.IdRedTmEq (term := term) (Id := tId) (Refl := tRefl)).

Section LR.
  Context `{ta : tag}
    `{!WfContext ta} `{!WfType ta} `{!Typing ta}
    `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
    `{!RedType ta} `{!RedTerm ta}.

  (** ** The relation at one level *)

  (** [LR l rec] is the relation at level [l], given the relations
      [rec j] of the levels [j < l], which only its universe case uses.
      Every case takes the term relation [R] it relates the types with
      as an argument, so the relation is in [Prop] at every level. *)

  Variables (l : nat) (rec : nat -> RedRel).

  Inductive LR : RedRel :=
  | LRU {Γ A B R} (h : URedTy l Γ A B) :
      RelEquiv R (URedTmEq (rec (URedTy_level h)) (URedTy_level h) Γ) ->
      LR Γ A B R
  | LRne {Γ A B R} (neA : neRedTy Γ A B) :
      RelEquiv R (neRedTmEq Γ (neRedTy_ty neA)) ->
      LR Γ A B R
  | LRPi {Γ A B R} (ΠA : ParamRedTy tProd Γ A B)
      (RA : DomRel Γ) (RB : CodRel Γ) :
      (forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
        LR Δ (domL ΠA)⟨ρ⟩ (domR ΠA)⟨ρ⟩ (RA Δ ρ)) ->
      (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RA Δ ρ a b ->
        LR Δ (codL ΠA)[a .: (ρ >> tRel)] (codR ΠA)[b .: (ρ >> tRel)]
          (RB Δ ρ a b)) ->
      RelEquiv R (PiRedTmEq ΠA RA RB) ->
      LR Γ A B R
  | LRSig {Γ A B R} (ΣA : ParamRedTy tSig Γ A B)
      (RA : DomRel Γ) (RB : CodRel Γ) :
      (forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
        LR Δ (domL ΣA)⟨ρ⟩ (domR ΣA)⟨ρ⟩ (RA Δ ρ)) ->
      (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RA Δ ρ a b ->
        LR Δ (codL ΣA)[a .: (ρ >> tRel)] (codR ΣA)[b .: (ρ >> tRel)]
          (RB Δ ρ a b)) ->
      RelEquiv R (SigRedTmEq ΣA RA RB) ->
      LR Γ A B R
  | LRNat {Γ A B R} (NA : NatRedTy Γ A B) :
      RelEquiv R (NatRedTmEq Γ) ->
      LR Γ A B R
  | LREmpty {Γ A B R} (NA : EmptyRedTy Γ A B) :
      RelEquiv R (EmptyRedTmEq Γ) ->
      LR Γ A B R
  | LRId {Γ A B R} (IA : IdRedTy Γ A B) (RT : term -> term -> Prop) :
      LR Γ (IdRedTy_tyL IA) (IdRedTy_tyR IA) RT ->
      (** As in LogRel-Coq, the carrier's term relation is a partial
          equivalence by assumption, which cuts a cycle between the
          properties of the relation. *)
      PER RT ->
      RT (IdRedTy_lhsL IA) (IdRedTy_lhsR IA) ->
      RT (IdRedTy_rhsL IA) (IdRedTy_rhsR IA) ->
      RelEquiv R (IdRedTmEq IA RT) ->
      LR Γ A B R
  | LRUnit {Γ A B R} (UA : UnitRedTy Γ A B) :
      RelEquiv R (UnitRedTmEq Γ) ->
      LR Γ A B R
  | LRBool {Γ A B R} (BA : BoolRedTy Γ A B) :
      RelEquiv R (BoolRedTmEq Γ) ->
      LR Γ A B R
  | LRSum {Γ A B R} (SA : SumRedTy Γ A B) (RL RR : term -> term -> Prop) :
      (** The summands are related in [Γ] only, as the carrier of an
          identity type is: a sum is positive, so its terms in [Γ] do
          not quantify over the weakenings of [Γ]. *)
      LR Γ (SumRedTy_lhsL SA) (SumRedTy_lhsR SA) RL ->
      LR Γ (SumRedTy_rhsL SA) (SumRedTy_rhsR SA) RR ->
      RelEquiv R (SumRedTmEq SA RL RR) ->
      LR Γ A B R.

End LR.

Arguments LRU {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _}.

Section Levels.
  Context `{ta : tag}
    `{!WfContext ta} `{!WfType ta} `{!Typing ta}
    `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
    `{!RedType ta} `{!RedTerm ta}.

  (** ** The relations of all levels *)

  (** [LogRelBelow l j] is the relation at level [j] when [j < l], and
      is empty otherwise; it is defined by recursion on [l], with the
      relation at level [l'] built from those below it. *)
  Fixpoint LogRelBelow (l : nat) : nat -> RedRel :=
    match l with
    | 0 => fun _ _ _ _ _ => False
    | S l' => fun j =>
        if Nat.eqb j l' then LR l' (LogRelBelow l') else LogRelBelow l' j
    end.

  (** The logical relation at level [l]. *)
  Definition LogRel (l : nat) : RedRel := LR l (LogRelBelow l).

  Lemma LogRelBelow_lt l j : j < l -> LogRelBelow l j = LogRel j.
  Proof.
    induction l as [|l ih]; intros hj; [lia|].
    cbn; destruct (Nat.eqb_spec j l) as [->|hne]; [reflexivity|].
    apply ih; lia.
  Qed.

  (** Reducibly convertible types and reducibly equal terms, at some
      term relation of the relation at level [l]. *)
  Definition RedTyEq (l : nat) (Γ : context) (A B : term) : Prop :=
    exists R, LogRel l Γ A B R.

  Definition RedTmEq (l : nat) (Γ : context) (t u A B : term) : Prop :=
    exists R, LogRel l Γ A B R /\ R t u.

End Levels.

Notation "[ Γ ||-< l > A ≅ B ]" := (RedTyEq l Γ A B)
  (at level 0, Γ, l, A, B at level 50) : typing_scope.
Notation "[ Γ ||-< l > A ]" := (RedTyEq l Γ A A) : typing_scope.
Notation "[ Γ ||-< l > t ≅ u : A ]" := (RedTmEq l Γ t u A A)
  (at level 0, Γ, l, t, u, A at level 50) : typing_scope.
Notation "[ Γ ||-< l > t : A ]" := (RedTmEq l Γ t t A A)
  (at level 0, Γ, l, t, A at level 50) : typing_scope.
