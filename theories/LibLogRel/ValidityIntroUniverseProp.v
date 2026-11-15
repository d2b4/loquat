(** Validity of universes, for the Prop-valued logical relations of D3
    and D5, generic over the terms and over the relation: in a valid
    context, the universe at a level is a valid type at every level
    above it ([VTyEq_U_prop]); the decodings of valid codes are valid
    types at the level of their universe ([VTyEq_El_prop]); the lift of
    valid codes is valid ([VTmEq_Lift_prop]), and its decoding
    valid-convertible to that of the code ([VTyEq_El_lift_prop]). The
    relation's rules for the universe, decodings and lifts are
    hypotheses, which each system proves of its own relation (its
    LogicalRelation/Introductions/Universe.v and Lift.v).

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Universe.v at commit 9ca549d, its
    UValid and univValid, for each universe of a hierarchy; the lifts
    are written here. Moved here from D3's
    Validity/Introductions/Universe.v and its copy in MLTTTarget, with
    the terms and the relation made parameters.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import TermFormers JudgmentNotations ValidityProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws
  FormerLaws Lifts.
Import UnscopedNotations.

Section ValidityIntroUniverseProp.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term} {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {SLaws : SubstitutionLaws term}
    `{Sort : HasSort term} `{El : HasEl term} `{Lift : HasLift term}
    {FLaws : FormerLaws (Sort := Sort)} {LLaws : LiftLaws (Lift := Lift) (El := El)}
    `{ta : tag} `{!WfContext term ta}.

  Variable RedTyEq : nat -> list term -> term -> term -> Prop.
  Variable RedTmEq : nat -> list term -> term -> term -> term -> term -> Prop.

  Local Notation VCtxOk := (VCtxOk RedTyEq RedTmEq).
  Local Notation VTyEq := (VTyEq RedTyEq RedTmEq).
  Local Notation VTmEq := (VTmEq RedTyEq RedTmEq).

  Hypothesis ty_U : forall {l Γ j},
    [|- Γ] -> j < l -> RedTyEq l Γ (Sort j) (Sort j).
  Hypothesis tm_U_El : forall {l Γ j a b},
    RedTmEq l Γ a b (Sort j) (Sort j) -> RedTyEq j Γ (El a) (El b).
  Hypothesis tm_Lift : forall {l l' Γ j a a'},
    S j < l' -> RedTmEq l Γ a a' (Sort j) (Sort j) ->
    RedTmEq l' Γ (Lift a) (Lift a') (Sort (S j)) (Sort (S j)).
  Hypothesis ty_El_lift : forall {l Γ j a a'},
    RedTmEq l Γ a a' (Sort j) (Sort j) -> RedTyEq j Γ (El (Lift a)) (El a').

  Theorem VTyEq_U_prop {l Γ j} : VCtxOk Γ -> j < l -> VTyEq l Γ (Sort j) (Sort j).
  Proof.
    intros [S h] hj; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    destruct (VCtx_wf_prop RedTyEq RedTmEq h hσ) as [wfΔ].
    rewrite !(Sort_subst (FormerLaws := FLaws)); exact (ty_U wfΔ hj).
  Qed.

  (** The decodings of valid codes. *)
  Theorem VTyEq_El_prop {l Γ j a a'} :
    VTmEq l Γ a a' (Sort j) -> VTyEq j Γ (El a) (El a').
  Proof.
    intros [S [h ha]]; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    destruct (ha _ _ _ hσ) as [_ haσ].
    rewrite (Sort_subst (FormerLaws := FLaws)) in haσ.
    rewrite !(El_subst (LiftLaws := LLaws)); exact (tm_U_El haσ).
  Qed.

  (** Lifts. *)
  Theorem VTmEq_Lift_prop {l l' Γ j a a'} :
    S j < l' -> VTmEq l Γ a a' (Sort j) ->
    VTmEq l' Γ (Lift a) (Lift a') (Sort (S j)).
  Proof.
    intros hj [S [h ha]]; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    destruct (VCtx_wf_prop RedTyEq RedTmEq h hσ) as [wfΔ].
    destruct (ha _ _ _ hσ) as [_ haσ].
    rewrite (Sort_subst (FormerLaws := FLaws)) in haσ.
    rewrite !(Sort_subst (FormerLaws := FLaws)), !(Lift_subst (LiftLaws := LLaws)).
    split; [exact (ty_U wfΔ hj)|exact (tm_Lift hj haσ)].
  Qed.

  Theorem VTyEq_El_lift_prop {l Γ j a a'} :
    VTmEq l Γ a a' (Sort j) -> VTyEq j Γ (El (Lift a)) (El a').
  Proof.
    intros [S [h ha]]; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    destruct (ha _ _ _ hσ) as [_ haσ].
    rewrite (Sort_subst (FormerLaws := FLaws)) in haσ.
    rewrite !(El_subst (LiftLaws := LLaws)), (Lift_subst (LiftLaws := LLaws)).
    exact (ty_El_lift haσ).
  Qed.

End ValidityIntroUniverseProp.
