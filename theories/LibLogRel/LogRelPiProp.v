(** The reducibility of dependent products in Prop, for the logical
    relations of D3 and D5, generic over the terms: the data of a type
    former with a domain and a codomain, shared with dependent sums,
    and the reducible equality of functions, given the term relations
    of the domain and of each instance of the codomain. Each of those
    systems' LogicalRelation/Definition/Def.v re-exports these and names
    them for its Π, λ and application.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), files
    theories/LogicalRelation/Definition/Poly.v and Pi.v at commit
    9ca549d, their ParamRedTyPack, isLRFun, PiRedTm and PiRedTmEq, with
    the reducibility packs of the domain and codomain replaced by
    families of term relations, indexed by terms rather than by
    reducibility proofs. McTT (Jang, Gaulin, Hu and Pientka, McTT: A
    Verified Kernel for a Proof Assistant, ICFP 2025) also uses
    relations there: the out_rel of its per_univ_elem_core_pi, in
    theories/Core/Semantic/PER/Definitions.v at commit 2643df3, is
    indexed by two values and a proof, in Prop, that the domain's
    relation relates them; here the index is the two terms alone.
    Moved here from the copies of D3's
    LogicalRelation/Definition/Pi.v in MLTTUniverses and MLTTTarget,
    with the terms made a parameter, λ and application made implicit
    arguments, and substitution and variables reached by instance
    resolution. The reducibility of functions is named isLRFunProp:
    LogRelPi.v's isLRFun is the relation in Type of D1, D2 and D2-W.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import JudgmentNotations GenericJudgments.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import RawWeakening WellWeakening.
Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Section Pi.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {Prod Lam App : term -> term -> term} `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}.

  (** [A] and [B] reduce to [T domL codL] and [T domR codR], for [T]
      the former of Π or Σ, with well-formed and convertible parts. *)
  Record ParamRedTy (T : term -> term -> term) (Γ : list term) (A B : term)
    : Set := {
    domL : term ;
    domR : term ;
    codL : term ;
    codR : term ;
    redL : [Γ |- A :⤳*: T domL codL] ;
    redR : [Γ |- B :⤳*: T domR codR] ;
    domTyL : [Γ |- domL] ;
    codTyL : [Γ ,, domL |- codL] ;
    domTyR : [Γ |- domR] ;
    codTyR : [Γ ,, domR |- codR] ;
    eqdom : [Γ |- domL ≅ domR] ;
    eq : [Γ |- T domL codL ≅ T domR codR] ;
  }.

  Arguments domL {_ _ _ _} _.
  Arguments domR {_ _ _ _} _.
  Arguments codL {_ _ _ _} _.
  Arguments codR {_ _ _ _} _.

  (** The type on the left, in weak-head normal form. *)
  Definition outTy {T Γ A B} (P : ParamRedTy T Γ A B) : term :=
    T (domL P) (codL P).

  (** The term relations of the domain, in every context [Δ] that
      weakens [Γ], and of the codomain at each pair of related terms of
      the domain. *)
  Definition DomRel (Γ : list term) : Type :=
    forall Δ, Δ ≤ Γ -> term -> term -> Prop.

  Definition CodRel (Γ : list term) : Type :=
    forall Δ, Δ ≤ Γ -> term -> term -> term -> term -> Prop.

  Variables (Γ : list term) (A B : term) (ΠA : ParamRedTy Prod Γ A B)
    (RA : DomRel Γ) (RB : CodRel Γ).

  (** A function in weak-head normal form is reducible when it is an
      abstraction whose body maps related arguments to related results,
      or a neutral. *)
  Inductive isLRFunProp : term -> Prop :=
  | LamLRFun (A' t : term) :
      [Γ |- A'] ->
      [Γ |- domL ΠA ≅ A'] ->
      (forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RA Δ ρ a b ->
        RB Δ ρ a b t[a .: (ρ >> ids)] t[b .: (ρ >> ids)]) ->
      isLRFunProp (Lam A' t)
  | NeLRFun (f : term) :
      [Γ |- f ~ f : outTy ΠA] ->
      isLRFunProp f.

  (** Two terms are reducibly equal functions when they reduce to
      reducible functions, convertible, whose applications to related
      arguments are related, in every weakening of [Γ]. *)
  Inductive PiRedTmEq (t u : term) : Prop :=
  | Build_PiRedTmEq (nfL nfR : term)
      (redL : [Γ |- t :⤳*: nfL : outTy ΠA])
      (redR : [Γ |- u :⤳*: nfR : outTy ΠA])
      (funL : isLRFunProp nfL)
      (funR : isLRFunProp nfR)
      (eq : [Γ |- nfL ≅ nfR : outTy ΠA])
      (eqApp : forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RA Δ ρ a b ->
        RB Δ ρ a b (App nfL⟨ρ⟩ a) (App nfR⟨ρ⟩ b)).

End Pi.

Arguments domL {_ _ _ _ _ _ _ _ _} _.
Arguments domR {_ _ _ _ _ _ _ _ _} _.
Arguments codL {_ _ _ _ _ _ _ _ _} _.
Arguments codR {_ _ _ _ _ _ _ _ _} _.
Arguments isLRFunProp {_ _ _ _ _ _ _ _ _ _ _ _ Γ A B} ΠA RA RB _.
Arguments PiRedTmEq {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Γ A B} ΠA RA RB t u.
