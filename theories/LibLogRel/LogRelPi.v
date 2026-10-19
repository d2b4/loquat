(** The reducibility of Π types and of terms at them, functions whose
    applications to reducible arguments are reducible in every weakened
    context, for the logical relations of the systems built from
    LogRel-Coq, generic over the terms. Each system's
    LogicalRelation/Definition/Pi.v re-exports these definitions, names
    them for its Π, λ and application, and gives the access to weak-head
    normal forms, whose proofs use its normal-form constructors.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Pi.v at commit 9ca549d:
    PiRedTyPack, PiRedTyAdequate, isLRFun, PiRedTmEq.appRed and the
    records PiRedTm and PiRedTmEq.
    Moved here from the copies of that file in MLTT, MLTTSigmaId and
    MLTTSigmaId_WeakJ, with the terms made a parameter, Π, λ and
    application made implicit arguments, substitution and variables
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


(** ** Reducibility of product types *)

Definition PiRedTyPack {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {Prod : term -> term -> term}
  `{ta : tag} `{!WfContext term ta} `{!WfType term ta} `{!ConvType term ta}
  `{!RedType term ta} :=
  ParamRedTyPack (T:=Prod).

Definition PiRedTyAdequate@{i j} {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {Prod : term -> term -> term}
  `{ta : tag} `{!WfContext term ta} `{!WfType term ta} `{!ConvType term ta}
  `{!RedType term ta}
  {Γ : list term} {A B : term}
  (R : list term -> term -> term -> (term -> term -> Type@{i}) -> Type@{j})
  (ΠA : PiRedTyPack@{i} (Prod:=Prod) Γ A B)
  : Type@{j} := PolyRedPackAdequate R ΠA.

Module PiRedTyPack := ParamRedTyPack.

Inductive isLRFun {term : Set} {RenT : Ren1 (nat -> nat) term term}
  {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
  {Prod Lam : term -> term -> term}
  `{ta : tag} `{!WfContext term ta}
  `{!WfType term ta} `{!ConvType term ta} `{!RedType term ta} `{!Typing term ta}
  `{!ConvTerm term ta} `{!ConvNeuConv term ta}
  {Γ : list term} {A B : term} (ΠA : PiRedTyPack (Prod:=Prod) Γ A B) : term -> Type :=
| LamLRFun : forall A' t : term,
    [Γ |- A'] ->
    [Γ |-  ΠA.(PiRedTyPack.domL) ≅ A'] ->
    (forall {Δ a b} (ρ : Δ ≤ Γ) (h : [ |- Δ ])
      (ha : [ ΠA.(PolyRedPack.shpRed) ρ h | Δ ||- a ≅ b : ΠA.(PiRedTyPack.domL)⟨ρ⟩ ]),
      [ΠA.(PolyRedPack.posRed) ρ h ha | Δ ||- t[a .: (ρ >> ids)] ≅ t[b .: (ρ >> ids)] : ΠA.(PiRedTyPack.codL)[a .: (ρ >> ids)]]) ->
  isLRFun ΠA (Lam A' t)
| NeLRFun : forall f : term, [Γ |- f ~ f : PiRedTyPack.outTy ΠA] -> isLRFun ΠA f.

Module PiRedTmEq.

  Import PiRedTyPack.

  Definition appRed {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {Prod App : term -> term -> term}
    `{ta : tag} `{!WfContext term ta} `{!WfType term ta} `{!ConvType term ta}
    `{!RedType term ta}
    {Γ A B} (ΠA : PiRedTyPack (Prod:=Prod) Γ A B) (nfL nfR : term) Δ a b :=
    forall (ρ : Δ ≤ Γ) (h : [ |- Δ ])
      (hab : [ΠA.(PolyRedPack.shpRed) ρ h | Δ ||- a ≅ b : ΠA.(domL)⟨ρ⟩ ] ),
      [ ΠA.(PolyRedPack.posRed) ρ h hab | Δ ||- App nfL⟨ρ⟩ a ≅ App nfR⟨ρ⟩ b : _ ].

  Arguments appRed /.

  Record PiRedTm {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {Prod Lam : term -> term -> term}
    `{ta : tag} `{!WfContext term ta}
    `{!WfType term ta} `{!ConvType term ta} `{!RedType term ta}
    `{!Typing term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta} `{!RedTerm term ta}
    {Γ : list term} {A B} {ΠA : PiRedTyPack (Prod:=Prod) Γ A B} {t : term}
  : Type := {
    nf : term;
    red : [ Γ |- t :⤳*: nf : outTy ΠA ];
    isfun : isLRFun (Lam:=Lam) ΠA nf;
  }.

  Arguments PiRedTm {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _}.

  Record PiRedTmEq {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {Prod Lam App : term -> term -> term}
    `{ta : tag} `{!WfContext term ta}
    `{!WfType term ta} `{!ConvType term ta} `{!RedType term ta}
    `{!Typing term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta} `{!RedTerm term ta}
    {Γ : list term} {A B : term} {ΠA : PiRedTyPack (Prod:=Prod) Γ A B} {t u : term}
  : Type := {
    redL : PiRedTm (Lam:=Lam) ΠA t ;
    redR : PiRedTm (Lam:=Lam) ΠA u ;
    eq : [ Γ |- redL.(nf) ≅ redR.(nf) : outTy ΠA ];
    eqApp {Δ a b} : appRed (App:=App) ΠA redL.(nf) redR.(nf) Δ a b;
  }.

  Arguments PiRedTmEq {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _ _ _.

End PiRedTmEq.

Export PiRedTmEq(PiRedTm,Build_PiRedTm,PiRedTmEq,Build_PiRedTmEq).
