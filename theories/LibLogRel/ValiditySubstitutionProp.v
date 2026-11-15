(** Substitution in validity, for the Prop-valued logical relations of D3
    and D5, generic over the terms and over the relation: substitutions
    related by a valid context extend by reducibly equal heads
    ([VCtx_scons_prop]) and lift under a binder ([VCtx_up_prop]), and
    substituting valid terms into valid types and terms gives valid
    types and terms ([VTyEq_subst1_prop], [VTmEq_subst1_prop]). The
    relation's laws, its escape, its weakening of terms and its relation
    of the last variable to itself are hypotheses, which each system
    proves of its own relation.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Properties.v at commit 9ca549d (consSubst,
    liftSubst', substS, substSTm). Moved here from D3's
    Validity/Substitution.v and its copy in MLTTTarget, with the terms
    and the relation made parameters.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import JudgmentNotations GenericJudgments GenericProperties ValidityProp
  ValidityStructuralProp.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws SubstLemmas WellWeakening
  WellWeakeningLemmas.
Import UnscopedNotations.
Local Open Scope list_scope.

Section ValiditySubstitutionProp.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term} {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {SLaws : SubstitutionLaws term}
    {subst_fun : (nat -> term) -> term -> term} {up_ren_fun : (nat -> nat) -> nat -> nat}
    {up_subst_fun : (nat -> term) -> nat -> term}
    {SFLaws : SubstFunctionLaws term subst_fun up_ren_fun up_subst_fun}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!RedType term ta} `{!RedTerm term ta}
    `{!WfContextProperties (term := term) (ta := ta)}.

  Variable RedTyEq : nat -> list term -> term -> term -> Prop.
  Variable RedTmEq : nat -> list term -> term -> term -> term -> term -> Prop.

  Hypothesis tm_level : forall {l l' Γ t u A},
    RedTmEq l Γ t u A A -> RedTyEq l' Γ A A -> RedTmEq l' Γ t u A A.
  Hypothesis ty_refl_l : forall {l Γ A B}, RedTyEq l Γ A B -> RedTyEq l Γ A A.
  Hypothesis ty_sym : forall {l Γ A B}, RedTyEq l Γ A B -> RedTyEq l Γ B A.
  Hypothesis tm_sym : forall {l Γ t u A}, RedTmEq l Γ t u A A -> RedTmEq l Γ u t A A.
  Hypothesis tm_trans : forall {l Γ t u v A},
    RedTmEq l Γ t u A A -> RedTmEq l Γ u v A A -> RedTmEq l Γ t v A A.
  Hypothesis tm_conv : forall {l l' Γ t u A B},
    RedTyEq l Γ A B -> RedTmEq l' Γ t u B B -> RedTmEq l Γ t u A A.
  Hypothesis tm_wk : forall {l Γ Δ t u A} (ρ : Δ ≤ Γ),
    [|- Δ] -> RedTmEq l Γ t u A A -> RedTmEq l Δ t⟨ρ⟩ u⟨ρ⟩ A⟨ρ⟩ A⟨ρ⟩.
  Hypothesis escape_ty : forall {l Γ A B}, RedTyEq l Γ A B -> inhabited (TypeConvWf Γ A B).
  (** The last variable is related to itself at a reducible type convertible to its own. *)
  Hypothesis var0 : forall {l Γ A A'}, RedTyEq l (A :: Γ) A' A' -> [A :: Γ |- A⟨↑⟩ ≅ A'] ->
    [Γ |- A] -> RedTmEq l (A :: Γ) (ids 0) (ids 0) A' A'.

  Local Notation VCtx := (VCtx RedTyEq RedTmEq).
  Local Notation VTyEq := (VTyEq RedTyEq RedTmEq).
  Local Notation VTmEq := (VTmEq RedTyEq RedTmEq).
  Local Notation singleSubstComm :=
    (@SubstLemmas.singleSubstComm term RenT SubstT VarT SLaws subst_fun up_ren_fun up_subst_fun SFLaws).
  Local Notation irrel := (VCtx_irrel_prop RedTyEq RedTmEq (@tm_level) (@ty_refl_l)).

  (** ** Extending and lifting related substitutions *)

  (** Related substitutions extended by reducibly equal heads, at any
      level, are related by the extended context. *)
  Lemma VCtx_scons_prop {Γ A S S' Δ σ σ' l t t'} :
    VCtx (A :: Γ) S' -> VCtx Γ S -> S Δ σ σ' ->
    RedTmEq l Δ t t' A[σ] A[σ] -> S' Δ (t .: σ) (t' .: σ').
  Proof.
    intros h' h hσ ht.
    inversion h' as [|Γ0 A0 l0 S0 S1 h0 hA0 hS0]; subst.
    pose proof (proj1 (irrel h h0 _ _ _) hσ) as hσ0.
    apply hS0; split; [exact hσ0|]; cbn.
    exact (tm_level ht (ty_refl_l (hA0 _ _ _ hσ0))).
  Qed.

  (** Related substitutions lift under a binder of the context. *)
  Lemma VCtx_up_prop {Γ A S S' Δ σ σ'} :
    VCtx (A :: Γ) S' -> VCtx Γ S -> S Δ σ σ' ->
    inhabited ([|- A[σ] :: Δ]) /\ S' (A[σ] :: Δ) (up_subst_fun σ) (up_subst_fun σ').
  Proof.
    intros h' h hσ.
    inversion h' as [|Γ0 A0 l0 S0 S1 h0 hA0 hS0]; subst.
    pose proof (proj1 (irrel h h0 _ _ _) hσ) as hσ0.
    destruct (VCtx_wf_prop RedTyEq RedTmEq h0 hσ0) as [wfΔ].
    destruct (escape_ty (hA0 _ _ _ hσ0)) as [[tyA _ _]].
    assert (wfΔA : [|- A[σ] :: Δ]) by (apply wfc_cons; assumption).
    split; [constructor; exact wfΔA|].
    pose proof (VCtx_wk_prop RedTyEq RedTmEq (@tm_wk) (@wk1 _ _ _ Δ A[σ]) h0 wfΔA hσ0) as hσ1.
    assert (hup : forall τ, forall n, (τ n)⟨@wk1 _ _ _ Δ A[σ]⟩ = (↑ >> up_subst_fun τ) n).
    { intros τ n; rewrite wk1_ren_on; unfold funcomp; rewrite up_subst_fun_eq; reflexivity. }
    pose proof (VCtx_ext_prop RedTyEq RedTmEq h0 hσ1 (hup σ) (hup σ')) as hσ2.
    apply hS0; split; [exact hσ2|].
    pose proof (ty_refl_l (hA0 _ _ _ (VCtx_refl_l_prop RedTyEq RedTmEq (@ty_sym) (@tm_sym) (@tm_trans)
      (@tm_conv) h0 hσ2))) as hA1.
    assert (EA : A[↑ >> up_subst_fun σ] = A[σ]⟨↑⟩).
    { rewrite ren_as_subst, subst_comp; apply subst_ext; intros n; unfold funcomp.
      rewrite up_subst_fun_eq; cbn; rewrite ren_as_subst; reflexivity. }
    rewrite EA in hA1 |- *.
    destruct (escape_ty hA1) as [[_ _ cA1]].
    rewrite (up_subst_fun_eq σ 0), (up_subst_fun_eq σ' 0); exact (var0 hA1 cA1 tyA).
  Qed.

  (** ** Substituting valid terms *)

  Theorem VTyEq_subst1_prop {l l' Γ A P Q n n'} :
    VTyEq l (A :: Γ) P Q -> VTmEq l' Γ n n' A -> VTyEq l Γ P[n..] Q[n'..].
  Proof.
    intros [S' [h' hPQ]] [S [h hn]]; exists S; split; [exact h|].
    intros Δ σ σ' hσ; destruct (hn _ _ _ hσ) as [_ hnσ].
    rewrite 2!singleSubstComm.
    exact (hPQ _ _ _ (VCtx_scons_prop h' h hσ hnσ)).
  Qed.

  Theorem VTmEq_subst1_prop {l l' Γ A P t u n n'} :
    VTmEq l (A :: Γ) t u P -> VTmEq l' Γ n n' A -> VTmEq l Γ t[n..] u[n'..] P[n..].
  Proof.
    intros [S' [h' htu]] hn.
    pose proof (VTmEq_trans_prop RedTyEq RedTmEq (@tm_level) (@ty_refl_l) (@ty_sym) (@tm_sym) (@tm_trans)
      (@tm_conv) hn (VTmEq_sym_prop RedTyEq RedTmEq (@ty_sym) (@tm_sym) (@tm_conv) hn)) as hnn.
    destruct hn as [S [h hn]]; exists S; split; [exact h|].
    intros Δ σ σ' hσ; destruct (hn _ _ _ hσ) as [_ hnσ].
    destruct (VTmEq_at_prop RedTyEq RedTmEq (@tm_level) (@ty_refl_l) hnn h _ _ _ hσ) as [_ hnnσ].
    rewrite !singleSubstComm; split.
    - exact (proj1 (htu _ _ _ (VCtx_scons_prop h' h hσ hnnσ))).
    - exact (proj2 (htu _ _ _ (VCtx_scons_prop h' h hσ hnσ))).
  Qed.

End ValiditySubstitutionProp.
