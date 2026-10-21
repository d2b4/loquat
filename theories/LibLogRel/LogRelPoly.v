(** The reducibility data of polynomials, a type of shapes with a
    dependent type of positions, and of the type formers built from
    them, for the logical relations of the systems built from
    LogRel-Coq, generic over the terms. Each system's
    LogicalRelation/Definition/Poly.v re-exports these records and
    definitions.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Poly.v at commit 9ca549d: the
    records PolyRedPack, PolyRedPackAdequate, ParamTy and
    ParamRedTyPack, and the definitions whred, outTy, whredL0 and
    whredR0, with the coercion from ParamRedTyPack to PolyRedPack.
    Moved here from the copies of that file in MLTT, MLTTSigmaId and
    MLTTSigmaId_WeakJ, with the terms, their renaming,
    substitution and variables made parameters, the predicate of
    weak-head normal types made an implicit argument, and the type of
    the reducibility relation written out in place of RedRel.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel.Tactics, LibLogRel.JudgmentNotations,
    LibLogRel.GenericJudgments, LibLogRel.LogRelPrelude,
    LibLogRel.AutoSubst, LibLogRel.Syntax.RawWeakening,
    LibLogRel.Syntax.WellWeakening.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Tactics JudgmentNotations GenericJudgments
  LogRelPrelude.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import RawWeakening WellWeakening.
Import UnscopedNotations.

Set Primitive Projections.
Set Universe Polymorphism.
Set Polymorphic Inductive Cumulativity.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

(** ** Reducibility of a polynomial A,, B  *)

Module PolyRedPack.

  (* A polynomial is a pair (shp, pos) of a type of shapes [Γ |- shp] and
    a dependent type of positions [Γ |- pos] *)
  (* This should be used as a common entry for Π, Σ, W and M types *)

  Record PolyRedPack@{i} {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!ConvType term ta}
    {Γ : list term} {shp shp' pos pos' : term}
  : Type (* @ max(Set, i+1) *) := {
    shpRed {Δ} (ρ : Δ ≤ Γ) : [ |- Δ ] -> LRPack@{i} Δ shp⟨ρ⟩ shp'⟨ρ⟩ ;
    posRed {Δ} {a b} (ρ : Δ ≤ Γ) (h : [ |- Δ ]) :
        [ (shpRed ρ h) |  Δ ||- a ≅ b : shp⟨ρ⟩ ≅ shp'⟨ρ⟩] ->
        LRPack@{i} Δ (pos[a .: (ρ >> ids)]) (pos'[b .: (ρ >> ids)]);
  }.

  Arguments PolyRedPack {_ _ _ _ _ _ _ _}.

  (** We separate the recursive "data", ie the fact that we have reducibility data (an LRPack)
  for the domain and codomain, and the fact that these are in the graph of the logical relation.
  This is crucial for Coq to accept the definition, because it makes the nesting simple enough
  to be accepted. We later on show an induction principle that does not have this separation to
  make reasoning easier. *)
  Record PolyRedPackAdequate@{i j} {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!ConvType term ta} {shp shp' pos pos' : term}
    {Γ : list term}
    {R : list term -> term -> term -> (term -> term -> Type@{i}) -> Type@{j}}
    {PA : PolyRedPack@{i} Γ shp shp' pos pos'}
  : Type@{j} := {
    shpAd {Δ} (ρ : Δ ≤ Γ) (h : [ |- Δ ]) : LRPackAdequate@{i j} R (PA.(shpRed) ρ h);
    posAd {Δ a b} (ρ : Δ ≤ Γ) (h : [ |- Δ ]) (ha : [ PA.(shpRed) ρ h | Δ ||- a ≅ b : shp⟨ρ⟩ ])
      : LRPackAdequate@{i j} R (PA.(posRed) ρ h ha);
  }.

  Arguments PolyRedPackAdequate {_ _ _ _ _ _ _ _ _ _ _ _ _}.

End PolyRedPack.

Export PolyRedPack(PolyRedPack, Build_PolyRedPack, PolyRedPackAdequate, Build_PolyRedPackAdequate).


Module ParamRedTyPack.

  Record ParamTy {term : Set} {T : term -> term -> term}
    `{ta : tag} `{!WfContext term ta} `{!WfType term ta} `{!ConvType term ta}
    `{!RedType term ta}
    {Γ : list term} {A dom cod : term} := {
      red : [Γ |- A :⤳*: T dom cod];
      domTy : [Γ |- dom] ;
      codTy : [Γ,, dom |- cod] ;
  }.

  Arguments ParamTy {_ _ _ _ _ _ _}.

  Definition whred {term : Set} {isType : term -> Type} {T : term -> term -> term}
    `{ta : tag} `{!WfContext term ta} `{!WfType term ta} `{!ConvType term ta}
    `{!RedType term ta}
    {Γ : list term} {A dom cod : term} :
    (forall a b, isType (T a b)) ->
    ParamTy (T:=T) Γ A dom cod -> TypeRedWhnf isType Γ A.
  Proof. intros h []; econstructor; tea; apply h. Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Record ParamRedTyPack {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {T : term -> term -> term}
    `{ta : tag} `{!WfContext term ta}
    `{!WfType term ta} `{!ConvType term ta} `{!RedType term ta}
    {Γ : list term} {A B : term}
  : Type := {
    domL : term ;
    domR : term ;
    codL : term ;
    codR : term ;
    redL : ParamTy (T:=T) Γ A domL codL ;
    redR : ParamTy (T:=T) Γ B domR codR ;
    eqdom : [Γ |- domL ≅ domR];
    eq : [Γ |- T domL codL ≅ T domR codR];

    polyRed : PolyRedPack Γ domL domR codL codR ;
  }.


  Arguments ParamRedTyPack {_ _ _ _ _ _ _ _ _ _}.

  Definition outTy {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {T : term -> term -> term}
    `{ta : tag} `{!WfContext term ta}
    `{!WfType term ta} `{!ConvType term ta} `{!RedType term ta}
    {Γ : list term} {A B : term} (PA : ParamRedTyPack (T:=T) Γ A B) :=
    T PA.(domL) PA.(codL).

  Arguments outTy {_ _ _ _ _ _ _ _ _ _ _ _ _} _ /.

  Definition whredL0 {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {isType : term -> Type} {T : term -> term -> term}
    `{ta : tag} `{!WfContext term ta} `{!WfType term ta} `{!ConvType term ta}
    `{!RedType term ta}
    {Γ : list term} {A B : term} :
    (forall a b, isType (T a b)) ->
    ParamRedTyPack (T:=T) Γ A B -> TypeRedWhnf isType Γ A.
  Proof. intros h []; now eapply whred. Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Definition whredR0 {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {isType : term -> Type} {T : term -> term -> term}
    `{ta : tag} `{!WfContext term ta} `{!WfType term ta} `{!ConvType term ta}
    `{!RedType term ta}
    {Γ : list term} {A B : term} :
    (forall a b, isType (T a b)) ->
    ParamRedTyPack (T:=T) Γ A B -> TypeRedWhnf isType Γ B.
  Proof. intros h []; now eapply whred. Defined. (* data: a witness in Type; matches and projections on it reduce *)

End ParamRedTyPack.

Export ParamRedTyPack(ParamRedTyPack, Build_ParamRedTyPack, outTy).
Coercion ParamRedTyPack.polyRed : ParamRedTyPack >-> PolyRedPack.
