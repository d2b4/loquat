(** Validity of D5's binary sums: the sum of valid types is a valid
    type, the code [cSum] of valid codes is a valid term of [U j], and
    the injections of valid terms are valid. The types of the branches
    of the eliminator, the motive at an injection of the variable, are
    valid when the motive is.

    Source: Written here, in the form of D5's
    MLTTTarget.Validity.Introductions.Pi and .Bool (after LogRel-Coq at
    commit 9ca549d, its PiValid and natValid), for the reducible sums
    of MLTTTarget.LogicalRelation.Introductions.Sum.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def,
    MLTTTarget.LogicalRelation.Irrelevance,
    MLTTTarget.LogicalRelation.Introductions.Sum,
    MLTTTarget.Validity.Validity, .Properties, .Structural,
    .Substitution.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Irrelevance.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Import Sum.
From Loquat.MLTTTarget.Validity Require Import Validity Properties
  Structural Substitution.

Section Sum.
  Context `{GenericTypingProperties}.

  Theorem VTyEq_sum {l Γ A A' B B'} :
    [Γ ||-v<l> A ≅ A'] -> [Γ ||-v<l> B ≅ B'] ->
    [Γ ||-v<l> tSum A B ≅ tSum A' B'].
  Proof.
    intros [S [h hA]] hB; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    exact (RedTyEq_sum (hA _ _ _ hσ) (VTyEq_at hB h _ _ _ hσ)).
  Qed.

  (** The code of sums. *)
  Theorem VTmEq_cSum {l Γ j a a' b b'} :
    [Γ ||-v<l> a ≅ a' : U j] -> [Γ ||-v<l> b ≅ b' : U j] -> j < l ->
    [Γ ||-v<l> cSum a b ≅ cSum a' b' : U j].
  Proof.
    intros [S [h ha]] hb hj; exists S; split; [exact h|].
    intros Δ σ σ' hσ; destruct (ha _ _ _ hσ) as [hU haσ].
    split; [exact hU|].
    exact (RedTmEq_cSum hj haσ (proj2 (VTmEq_at hb h _ _ _ hσ))).
  Qed.

  (** ** The injections *)

  Theorem VTmEq_inl {l Γ A A' B B' a a'} :
    [Γ ||-v<l> A ≅ A'] -> [Γ ||-v<l> B ≅ B'] -> [Γ ||-v<l> a ≅ a' : A] ->
    [Γ ||-v<l> tInl A B a ≅ tInl A' B' a' : tSum A B].
  Proof.
    intros hA hB [S [h ha]]; exists S; split; [exact h|].
    intros Δ σ σ' hσ; destruct (ha _ _ _ hσ) as [_ haσ]; split.
    - exact (VTyEq_at (VTyEq_sum (VTyEq_refl_l hA) (VTyEq_refl_l hB))
        h _ _ _ hσ).
    - exact (RedTmEq_inl (VTyEq_at hA h _ _ _ hσ) (VTyEq_at hB h _ _ _ hσ)
        haσ).
  Qed.

  Theorem VTmEq_inr {l Γ A A' B B' b b'} :
    [Γ ||-v<l> A ≅ A'] -> [Γ ||-v<l> B ≅ B'] -> [Γ ||-v<l> b ≅ b' : B] ->
    [Γ ||-v<l> tInr A B b ≅ tInr A' B' b' : tSum A B].
  Proof.
    intros hA hB [S [h hb]]; exists S; split; [exact h|].
    intros Δ σ σ' hσ; destruct (hb _ _ _ hσ) as [_ hbσ]; split.
    - exact (VTyEq_at (VTyEq_sum (VTyEq_refl_l hA) (VTyEq_refl_l hB))
        h _ _ _ hσ).
    - exact (RedTmEq_inr (VTyEq_at hA h _ _ _ hσ) (VTyEq_at hB h _ _ _ hσ)
        hbσ).
  Qed.

  (** ** The types of the branches under substitutions *)

  Lemma subst_inlBranch (P A B : term) (σ : nat -> term) :
    P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑[up_term_term σ] =
    P[up_term_term σ][tInl A[σ]⟨↑⟩ B[σ]⟨↑⟩ (tRel 0)]⇑.
  Proof. bsimpl; substify; now asimpl. Qed.

  Lemma subst_inrBranch (P A B : term) (σ : nat -> term) :
    P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑[up_term_term σ] =
    P[up_term_term σ][tInr A[σ]⟨↑⟩ B[σ]⟨↑⟩ (tRel 0)]⇑.
  Proof. bsimpl; substify; now asimpl. Qed.

  Lemma scons_inlBranch (P A B a : term) (σ : nat -> term) :
    P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑[a .: σ] =
    P[up_term_term σ][(tInl A[σ] B[σ] a)..].
  Proof. bsimpl; substify; now asimpl. Qed.

  Lemma scons_inrBranch (P A B b : term) (σ : nat -> term) :
    P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑[b .: σ] =
    P[up_term_term σ][(tInr A[σ] B[σ] b)..].
  Proof. bsimpl; substify; now asimpl. Qed.

  Lemma single_inlBranch (P A B a : term) :
    P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑[a..] = P[(tInl A B a)..].
  Proof. bsimpl; substify; now asimpl. Qed.

  Lemma single_inrBranch (P A B b : term) :
    P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑[b..] = P[(tInr A B b)..].
  Proof. bsimpl; substify; now asimpl. Qed.

  (** The motive at an injection of the variable, the type of a
      branch, is valid. *)
  Lemma VTyEq_inlBranch {l Γ A A' B B' P P'} :
    [Γ ||-v<l> A ≅ A'] -> [Γ ||-v<l> B ≅ B'] ->
    [Γ ,, tSum A B ||-v<l> P ≅ P'] ->
    [Γ ,, A ||-v<l> P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑ ≅
      P'[tInl A'⟨↑⟩ B'⟨↑⟩ (tRel 0)]⇑].
  Proof.
    intros hA hB [S2 [h2 hP]].
    inversion h2 as [|Γ0 X l0 S S2' h hX hS2]; subst.
    destruct (VCtx_snoc (VTyEq_refl_l hA)) as [S1 h1].
    exists S1; split; [exact h1|]; intros Δ σ σ' hσ.
    inversion h1 as [|Γ1 A1 l1 S0 S1' h0 hA1 hS1]; subst.
    destruct (proj1 (hS1 _ _ _) hσ) as [htl hhd].
    rewrite (VCtx_irrel h0 h) in htl.
    pose proof (RedTmEq_level hhd (VTyEq_at (VTyEq_refl_l hA) h _ _ _
      (VCtx_refl_l h htl))) as hhd'.
    pose proof (hP _ _ _ (VCtx_scons h2 h htl (RedTmEq_inl
      (VTyEq_at hA h _ _ _ htl) (VTyEq_at hB h _ _ _ htl) hhd'))) as hPσ.
    revert hPσ; now bsimpl.
  Qed.

  Lemma VTyEq_inrBranch {l Γ A A' B B' P P'} :
    [Γ ||-v<l> A ≅ A'] -> [Γ ||-v<l> B ≅ B'] ->
    [Γ ,, tSum A B ||-v<l> P ≅ P'] ->
    [Γ ,, B ||-v<l> P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑ ≅
      P'[tInr A'⟨↑⟩ B'⟨↑⟩ (tRel 0)]⇑].
  Proof.
    intros hA hB [S2 [h2 hP]].
    inversion h2 as [|Γ0 X l0 S S2' h hX hS2]; subst.
    destruct (VCtx_snoc (VTyEq_refl_l hB)) as [S1 h1].
    exists S1; split; [exact h1|]; intros Δ σ σ' hσ.
    inversion h1 as [|Γ1 B1 l1 S0 S1' h0 hB1 hS1]; subst.
    destruct (proj1 (hS1 _ _ _) hσ) as [htl hhd].
    rewrite (VCtx_irrel h0 h) in htl.
    pose proof (RedTmEq_level hhd (VTyEq_at (VTyEq_refl_l hB) h _ _ _
      (VCtx_refl_l h htl))) as hhd'.
    pose proof (hP _ _ _ (VCtx_scons h2 h htl (RedTmEq_inr
      (VTyEq_at hA h _ _ _ htl) (VTyEq_at hB h _ _ _ htl) hhd'))) as hPσ.
    revert hPσ; now bsimpl.
  Qed.

End Sum.
