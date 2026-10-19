(** The reducibility of Σ types and of terms at them, pairs and
    neutrals whose projections are reducible in every weakened context,
    for the logical relations of the systems built from LogRel-Coq that
    have Σ types, generic over the terms. Each system's
    LogicalRelation/Definition/Sig.v re-exports these definitions, names
    them for its Σ, pairs and projections, and gives the access to
    weak-head normal forms, whose proofs use its normal-form
    constructors.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Sig.v at commit 9ca549d:
    SigRedTyPack, SigRedTyAdequate, isLRPair and the records SigRedTm
    and SigRedTmEq.
    Moved here from the copies of that file in MLTTSigmaId and
    MLTTSigmaId_WeakJ, with the terms made a parameter, Σ, pairs and
    projections made implicit arguments, substitution and variables
    reached by instance resolution, and the type of the reducibility
    relation written out in place of RedRel.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel.Tactics, LibLogRel.JudgmentNotations,
    LibLogRel.GenericJudgments, LibLogRel.NotationsLogRel,
    LibLogRel.LogRelPrelude, LibLogRel.LogRelPoly, LibLogRel.AutoSubst,
    LibLogRel.Syntax.RawWeakening, LibLogRel.Syntax.WellWeakening.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Tactics JudgmentNotations GenericJudgments
  NotationsLogRel LogRelPrelude LogRelPoly.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import RawWeakening WellWeakening.
Import UnscopedNotations.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.


(** ** Reducibility of dependent sum types *)

Definition SigRedTyPack {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {Sig : term -> term -> term}
  `{ta : tag} `{!WfContext term ta} `{!WfType term ta} `{!ConvType term ta}
  `{!RedType term ta} :=
  ParamRedTyPack (T:=Sig).

Definition SigRedTyAdequate@{i j} {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {Sig : term -> term -> term}
  `{ta : tag} `{!WfContext term ta} `{!WfType term ta} `{!ConvType term ta}
  `{!RedType term ta}
  {Γ : list term} {A B : term}
  (R : list term -> term -> term -> (term -> term -> Type@{i}) -> Type@{j})
  (ΣA : SigRedTyPack@{i} (Sig:=Sig) Γ A B)
  : Type@{j} := PolyRedPackAdequate R ΣA.

Module SigRedTyPack := ParamRedTyPack.

Inductive isLRPair {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {Sig : term -> term -> term} {Pair : term -> term -> term -> term -> term}
  `{ta : tag} `{!WfContext term ta}
  `{!WfType term ta} `{!ConvType term ta} `{!RedType term ta} `{!Typing term ta}
  `{!ConvTerm term ta} `{!ConvNeuConv term ta}
  {Γ : list term} {A B : term} (ΣA : SigRedTyPack (Sig:=Sig) Γ A B) : term -> Type :=
| PairLRPair : forall (A' B' a b : term)
      (wtydom : [Γ |- A'])
      (convtydom : [Γ |- SigRedTyPack.domL ΣA ≅ A'])
      (wtycod : [Γ |- B'[a..]])
      (convtycod : [Γ |- (SigRedTyPack.codL ΣA)[a..] ≅ B'[a..]])
  (rfst : forall {Δ} (ρ : Δ ≤ Γ) (h : [ |- Δ ]),
      [ΣA.(PolyRedPack.shpRed) ρ h | Δ ||- a⟨ρ⟩ ≅ a⟨ρ⟩ : (SigRedTyPack.domL ΣA)⟨ρ⟩])
  (rsnd : forall {Δ} (ρ : Δ ≤ Γ) (h : [ |- Δ ]),
      [ΣA.(PolyRedPack.posRed) ρ h (rfst ρ h) | Δ ||- b⟨ρ⟩ ≅ b⟨ρ⟩ : (SigRedTyPack.codL ΣA)[a⟨ρ⟩ .: (ρ >> ids)] ]),

  isLRPair ΣA (Pair A' B' a b)

| NeLRPair : forall p : term, [Γ |- p ~ p : SigRedTyPack.outTy ΣA] -> isLRPair ΣA p.

Module SigRedTmEq.

  Record SigRedTm {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {Sig : term -> term -> term} {Pair : term -> term -> term -> term -> term}
    `{ta : tag} `{!WfContext term ta}
    `{!WfType term ta} `{!ConvType term ta} `{!RedType term ta}
    `{!Typing term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta} `{!RedTerm term ta}
    {Γ : list term} {A B : term} {ΣA : SigRedTyPack (Sig:=Sig) Γ A B} {t : term}
  : Type := {
    nf : term;
    red : [ Γ |- t :⤳*: nf : SigRedTyPack.outTy ΣA ];
    ispair : isLRPair (Pair:=Pair) ΣA nf;
  }.

  Arguments SigRedTm {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _}.

  Record SigRedTmEq {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {Sig : term -> term -> term} {Pair : term -> term -> term -> term -> term}
    {Fst Snd : term -> term}
    `{ta : tag} `{!WfContext term ta}
    `{!WfType term ta} `{!ConvType term ta} `{!RedType term ta}
    `{!Typing term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta} `{!RedTerm term ta}
    {Γ : list term} {A B : term} {ΣA : SigRedTyPack (Sig:=Sig) Γ A B} {t u : term}
  : Type := {
    redL : SigRedTm (Pair:=Pair) ΣA t ;
    redR : SigRedTm (Pair:=Pair) ΣA u ;
    eq : [ Γ |- redL.(nf) ≅ redR.(nf) : SigRedTyPack.outTy ΣA ];
    eqFst [Δ] (ρ : Δ ≤ Γ) (h : [ |- Δ ]) :
      [ΣA.(PolyRedPack.shpRed) ρ h | Δ ||- Fst redL.(nf)⟨ρ⟩ ≅ Fst redR.(nf)⟨ρ⟩ : ΣA.(ParamRedTyPack.domL)⟨ρ⟩] ;
    eqSnd [Δ] (ρ : Δ ≤ Γ) (h : [ |- Δ ]) :
      [ΣA.(PolyRedPack.posRed) ρ h (eqFst ρ h) | Δ ||- Snd redL.(nf)⟨ρ⟩ ≅ Snd redR.(nf)⟨ρ⟩ : _] ;
  }.

  Arguments SigRedTmEq {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _}.

End SigRedTmEq.

Export SigRedTmEq(SigRedTm,Build_SigRedTm,SigRedTmEq,Build_SigRedTmEq).
