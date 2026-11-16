(** The parts of reducible Π and Σ types in the Prop-valued logical
    relations of D3 and D5, generic over the terms, over the former and
    over the relation: when a type's domain is related to itself at a
    term relation in every weakening, and its codomain at every pair of
    related arguments, those term relations are reducible equality at
    the domain and at the codomain at the first argument, both ways.
    The irrelevance of the relation and the reflexivity of reducible
    equality on the left are hypotheses, which each system proves of its
    own relation.

    Source: Written here. Moved from the proofs of [RedTmEq_funext_prop]
    and [RedTmEq_sig_ext_prop] in LogRelIntroFunextProp.v and
    LogRelIntroSigExtProp.v, which stated these inline, as did D3's and
    D5's LogicalRelation/Introductions/Lambda.v and SigmaPair.v.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import JudgmentNotations GenericJudgments
  LogRelPreludeProp LogRelPiProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RawWeakening WellWeakening.
Import UnscopedNotations.

Section IntroParamPartsProp.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    `{ta : tag} `{!WfContext term ta}.

  (** The relation, at a level, between two types in a context, with
      its term relation. *)
  Variable LogRel : nat -> list term -> term -> term -> (term -> term -> Prop) -> Prop.

  (** Reducibly equal terms, as the systems define them. *)
  Local Notation RedTmEq l Γ t u A := (exists R, LogRel l Γ A A R /\ R t u).

  Context {l : nat} {Γ : list term} {F G : term} {RA : DomRel Γ} {RB : CodRel Γ}.

  (** The domain's and the codomain's relations, at the type's own
      parts. *)
  Hypothesis hdom : forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> LogRel l Δ F⟨ρ⟩ F⟨ρ⟩ (RA Δ ρ).
  Hypothesis hcod : forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RA Δ ρ a b ->
    LogRel l Δ G[a .: (ρ >> ids)] G[b .: (ρ >> ids)] (RB Δ ρ a b).

  (** Terms related by the domain's relation are reducibly equal at
      the domain, and conversely. *)
  Lemma param_dom_tm : forall Δ (ρ : Δ ≤ Γ) a b,
    [|- Δ] -> RA Δ ρ a b -> RedTmEq l Δ a b F⟨ρ⟩.
  Proof. intros Δ ρ a b wfΔ hab; exists (RA Δ ρ); exact (conj (hdom Δ ρ wfΔ) hab). Qed.

  Section Irrel.
    Hypothesis irrel : forall {l l' Γ A B B' R R'},
      LogRel l Γ A B R -> LogRel l' Γ A B' R' -> RelEquiv R R'.

    Lemma param_tm_dom : forall Δ (ρ : Δ ≤ Γ) a b,
      [|- Δ] -> RedTmEq l Δ a b F⟨ρ⟩ -> RA Δ ρ a b.
    Proof.
      intros Δ ρ a b wfΔ [R [h hab]]; exact (proj1 (irrel h (hdom Δ ρ wfΔ) _ _) hab).
    Qed.

    (** Terms reducibly equal at the codomain at the first argument are
        related by the codomain's relation, and conversely. *)
    Lemma param_tm_cod : forall Δ (ρ : Δ ≤ Γ) a b x y,
      [|- Δ] -> RA Δ ρ a b -> RedTmEq l Δ x y G[a .: (ρ >> ids)] -> RB Δ ρ a b x y.
    Proof.
      intros Δ ρ a b x y wfΔ hab [R [h hxy]].
      exact (proj1 (irrel h (hcod Δ a b ρ wfΔ hab) _ _) hxy).
    Qed.

    Hypothesis tm_refl_l : forall {l Γ t u A}, RedTmEq l Γ t u A -> RedTmEq l Γ t t A.

    Lemma param_cod_tm : forall Δ (ρ : Δ ≤ Γ) a b x y,
      [|- Δ] -> RA Δ ρ a b -> RB Δ ρ a b x y -> RedTmEq l Δ x y G[a .: (ρ >> ids)].
    Proof.
      intros Δ ρ a b x y wfΔ hab hxy.
      pose proof (param_tm_dom Δ ρ a a wfΔ (tm_refl_l (param_dom_tm Δ ρ a b wfΔ hab))) as haa.
      exists (RB Δ ρ a a); split; [exact (hcod Δ a a ρ wfΔ haa)|].
      exact (proj1 (irrel (hcod Δ a b ρ wfΔ hab) (hcod Δ a a ρ wfΔ haa) _ _) hxy).
    Qed.
  End Irrel.
End IntroParamPartsProp.
