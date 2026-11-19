(** The reducibility of dependent sums in Prop, for the logical
    relations of D3 and D5, generic over the terms: the reducible
    equality of pairs, given the term relations of the first component
    and of each instance of the second, over the data of a type former
    of LogRelPiProp.v. Each of those systems'
    LogicalRelation/Definition/Def.v re-exports these and names them
    for its pairs and projections.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Sig.v at commit 9ca549d, its
    isLRPair, SigRedTm and SigRedTmEq, with the reducibility packs of
    the components replaced by the families of term relations of
    LogRelPiProp.v; the relation of the second projections is indexed
    by the first projections rather than by the proof that they are
    related. Moved here from the copies of D3's
    LogicalRelation/Definition/Sig.v in MLTTUniverses and MLTTTarget,
    with the terms made a parameter, pairs and projections made
    implicit arguments, and substitution and variables reached by
    instance resolution. The reducibility of pairs is named
    isLRPairProp: LogRelSig.v's isLRPair is the relation in Type of D2
    and D2-W.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import JudgmentNotations GenericJudgments LogRelPiProp.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import RawWeakening WellWeakening.
Import UnscopedNotations.

Section Sig.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {Sig : term -> term -> term} {Pair : term -> term -> term -> term -> term}
    {Fst Snd : term -> term} `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}.

  Variables (Γ : list term) (A B : term) (ΣA : ParamRedTy Sig Γ A B)
    (RA : DomRel Γ) (RB : CodRel Γ).

  (** A pair in weak-head normal form is reducible when its components
      are related to themselves in every weakening of [Γ], or when it is
      a neutral. *)
  Inductive isLRPairProp : term -> Prop :=
  | PairLRPair (A' B' a b : term) :
      [Γ |- A'] ->
      [Γ |- domL ΣA ≅ A'] ->
      [Γ |- B'[a..]] ->
      [Γ |- (codL ΣA)[a..] ≅ B'[a..]] ->
      (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> RA Δ ρ a⟨ρ⟩ a⟨ρ⟩) ->
      (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> RB Δ ρ a⟨ρ⟩ a⟨ρ⟩ b⟨ρ⟩ b⟨ρ⟩) ->
      isLRPairProp (Pair A' B' a b)
  | NeLRPair (p : term) :
      [Γ |- p ~ p : outTy ΣA] ->
      isLRPairProp p.

  (** Two terms are reducibly equal pairs when they reduce to reducible
      pairs, convertible, whose first and second projections are
      related, in every weakening of [Γ]. *)
  Inductive SigRedTmEq (t u : term) : Prop :=
  | Build_SigRedTmEq (nfL nfR : term)
      (redL : [Γ |- t :⤳*: nfL : outTy ΣA])
      (redR : [Γ |- u :⤳*: nfR : outTy ΣA])
      (pairL : isLRPairProp nfL)
      (pairR : isLRPairProp nfR)
      (eq : [Γ |- nfL ≅ nfR : outTy ΣA])
      (eqFst : forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
        RA Δ ρ (Fst nfL⟨ρ⟩) (Fst nfR⟨ρ⟩))
      (eqSnd : forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
        RB Δ ρ (Fst nfL⟨ρ⟩) (Fst nfR⟨ρ⟩) (Snd nfL⟨ρ⟩) (Snd nfR⟨ρ⟩)).

End Sig.

Arguments isLRPairProp {_ _ _ _ _ _ _ _ _ _ _ _ Γ A B} ΣA RA RB _.
Arguments SigRedTmEq {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Γ A B} ΣA RA RB t u.
