(** Reducibility of the terms of D5's dependent sums, given the term
    relations of the first component and of each instance of the type
    of the second: pairs and neutrals whose projections are related.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Definition/Sig.v at commit 9ca549d, its
    isLRPair, SigRedTm and SigRedTmEq, with the reducibility packs
    replaced by the families of term relations of Pi.v; the relation of
    the second projections is indexed by the first projections rather
    than by the proof that they are related.
    The file is D3's MLTTUniverses.LogicalRelation.Definition.Sig,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Pi, Stdlib.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Pi.

Section Sig.
  Context `{ta : tag}
    `{!WfContext ta} `{!WfType ta} `{!Typing ta}
    `{!ConvType ta} `{!ConvTerm ta} `{!ConvNeuConv ta}
    `{!RedType ta} `{!RedTerm ta}.

  Variables (Γ : context) (A B : term) (ΣA : ParamRedTy tSig Γ A B)
    (RA : DomRel Γ) (RB : CodRel Γ).

  (** A pair in weak-head normal form is reducible when its components
      are related to themselves in every weakening of [Γ], or when it is
      a neutral. *)
  Inductive isLRPair : term -> Prop :=
  | PairLRPair (A' B' a b : term) :
      [Γ |- A'] ->
      [Γ |- domL ΣA ≅ A'] ->
      [Γ |- B'[a..]] ->
      [Γ |- (codL ΣA)[a..] ≅ B'[a..]] ->
      (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> RA Δ ρ a⟨ρ⟩ a⟨ρ⟩) ->
      (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> RB Δ ρ a⟨ρ⟩ a⟨ρ⟩ b⟨ρ⟩ b⟨ρ⟩) ->
      isLRPair (tPair A' B' a b)
  | NeLRPair (p : term) :
      [Γ |- p ~ p : outTy ΣA] ->
      isLRPair p.

  (** Two terms are reducibly equal pairs when they reduce to reducible
      pairs, convertible, whose first and second projections are
      related, in every weakening of [Γ]. *)
  Inductive SigRedTmEq (t u : term) : Prop :=
  | Build_SigRedTmEq (nfL nfR : term)
      (redL : [Γ |- t :⤳*: nfL : outTy ΣA])
      (redR : [Γ |- u :⤳*: nfR : outTy ΣA])
      (pairL : isLRPair nfL)
      (pairR : isLRPair nfR)
      (eq : [Γ |- nfL ≅ nfR : outTy ΣA])
      (eqFst : forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
        RA Δ ρ (tFst nfL⟨ρ⟩) (tFst nfR⟨ρ⟩))
      (eqSnd : forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
        RB Δ ρ (tFst nfL⟨ρ⟩) (tFst nfR⟨ρ⟩) (tSnd nfL⟨ρ⟩) (tSnd nfR⟨ρ⟩)).

End Sig.

Arguments isLRPair {_ _ _ _ _ _ Γ A B} ΣA RA RB _.
Arguments SigRedTmEq {_ _ _ _ _ _ _ _ _ Γ A B} ΣA RA RB t u.
