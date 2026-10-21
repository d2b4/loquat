(** Structural properties of D5's validity: any relation of the context
    serves, valid convertibility and equality are symmetric and
    transitive and hold at every higher level, terms valid at a type
    are valid at any type valid-convertible to it, a valid type
    extends a valid context, and the last type of a context may be
    replaced by a valid-convertible one.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), files
    theories/Validity/Irrelevance.v (irrelevanceSubst, symValidTy and
    the symmetry, transitivity and conversion of valid judgments),
    theories/Validity/Properties.v and theories/Validity/Validity.v
    (validSnoc) at commit 9ca549d, for D5's validity.

    The file is D3's MLTTUniverses.Validity.Structural,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def,
    MLTTTarget.LogicalRelation.Symmetry, .Transitivity,
    .Cumulativity, .Irrelevance, .Conversion,
    MLTTTarget.Validity.Validity, .Properties.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Symmetry
  Transitivity Cumulativity Irrelevance Conversion.
From Loquat.MLTTTarget.Validity Require Import Validity Properties.

Section Structural.
  Context `{GenericTypingProperties}.

  (** ** Any relation of the context serves *)

  Lemma VTyEq_at {l Γ A B S} :
    [Γ ||-v<l> A ≅ B] -> VCtx Γ S ->
    forall Δ σ σ', S Δ σ σ' -> [Δ ||-<l> A[σ] ≅ B[σ']].
  Proof.
    intros [S0 [h0 hAB]] h Δ σ σ' hσ.
    exact (hAB _ _ _ (proj2 (VCtx_irrel h0 h _ _ _) hσ)).
  Qed.

  Lemma VTmEq_at {l Γ t u A S} :
    [Γ ||-v<l> t ≅ u : A] -> VCtx Γ S ->
    forall Δ σ σ', S Δ σ σ' ->
      [Δ ||-<l> A[σ] ≅ A[σ']] /\ [Δ ||-<l> t[σ] ≅ u[σ'] : A[σ]].
  Proof.
    intros [S0 [h0 htu]] h Δ σ σ' hσ.
    exact (htu _ _ _ (proj2 (VCtx_irrel h0 h _ _ _) hσ)).
  Qed.

  Lemma VTyEq_ctx {l Γ A B} : [Γ ||-v<l> A ≅ B] -> [||-v Γ].
  Proof. intros [S [h _]]; exists S; exact h. Qed.

  Lemma VTmEq_ctx {l Γ t u A} : [Γ ||-v<l> t ≅ u : A] -> [||-v Γ].
  Proof. intros [S [h _]]; exists S; exact h. Qed.

  (** The type of valid terms is valid. *)
  Lemma VTmEq_ty {l Γ t u A} : [Γ ||-v<l> t ≅ u : A] -> [Γ ||-v<l> A].
  Proof.
    intros [S [h htu]]; exists S; split; [exact h|].
    intros Δ σ σ' hσ; exact (proj1 (htu _ _ _ hσ)).
  Qed.

  (** ** Symmetry and transitivity *)

  Lemma VTyEq_sym {l Γ A B} : [Γ ||-v<l> A ≅ B] -> [Γ ||-v<l> B ≅ A].
  Proof.
    intros [S [h hAB]]; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    exact (RedTyEq_sym (hAB _ _ _ (VCtx_sym h hσ))).
  Qed.

  Lemma VTyEq_trans {l l' Γ A B C} :
    [Γ ||-v<l> A ≅ B] -> [Γ ||-v<l'> B ≅ C] -> [Γ ||-v<l> A ≅ C].
  Proof.
    intros [S [h hAB]] hBC; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    exact (RedTyEq_trans (hAB _ _ _ hσ)
      (VTyEq_at hBC h _ _ _ (VCtx_refl_l h (VCtx_sym h hσ)))).
  Qed.

  Lemma VTyEq_refl_l {l Γ A B} : [Γ ||-v<l> A ≅ B] -> [Γ ||-v<l> A].
  Proof. intros h; exact (VTyEq_trans h (VTyEq_sym h)). Qed.

  Lemma VTmEq_sym {l Γ t u A} :
    [Γ ||-v<l> t ≅ u : A] -> [Γ ||-v<l> u ≅ t : A].
  Proof.
    intros [S [h htu]]; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    destruct (htu _ _ _ hσ) as [hA _], (htu _ _ _ (VCtx_sym h hσ)) as [_ ht].
    split; [exact hA|exact (RedTmEq_conv hA (RedTmEq_sym ht))].
  Qed.

  Lemma VTmEq_trans {l Γ t u v A} :
    [Γ ||-v<l> t ≅ u : A] -> [Γ ||-v<l> u ≅ v : A] -> [Γ ||-v<l> t ≅ v : A].
  Proof.
    intros [S [h htu]] huv; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    destruct (htu _ _ _ hσ) as [hA ht],
      (VTmEq_at huv h _ _ _ (VCtx_refl_l h (VCtx_sym h hσ))) as [_ hu].
    split; [exact hA|exact (RedTmEq_trans ht (RedTmEq_conv hA hu))].
  Qed.

  (** ** Levels and conversion *)

  Lemma VTyEq_cumu {l l' Γ A B} :
    l <= l' -> [Γ ||-v<l> A ≅ B] -> [Γ ||-v<l'> A ≅ B].
  Proof.
    intros hl [S [h hAB]]; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    exact (RedTyEq_cumu hl (hAB _ _ _ hσ)).
  Qed.

  Lemma VTmEq_cumu {l l' Γ t u A} :
    l <= l' -> [Γ ||-v<l> t ≅ u : A] -> [Γ ||-v<l'> t ≅ u : A].
  Proof.
    intros hl [S [h htu]]; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    destruct (htu _ _ _ hσ) as [hA ht].
    exact (conj (RedTyEq_cumu hl hA) (RedTmEq_cumu hl ht)).
  Qed.

  (** Terms valid at a type are valid at a type valid-convertible to
      it, at the level of the latter. *)
  Theorem VTmEq_conv {l l' Γ t u A B} :
    [Γ ||-v<l> A ≅ B] -> [Γ ||-v<l'> t ≅ u : B] -> [Γ ||-v<l> t ≅ u : A].
  Proof.
    intros hAB htu; destruct (VTyEq_refl_l hAB) as [S [h hA]].
    exists S; split; [exact h|]; intros Δ σ σ' hσ; split; [exact (hA _ _ _ hσ)|].
    exact (RedTmEq_conv (VTyEq_at hAB h _ _ _ (VCtx_refl_l h hσ))
      (proj2 (VTmEq_at htu h _ _ _ hσ))).
  Qed.

  (** ** Context extension *)

  Theorem VCtx_snoc {l Γ A} : [Γ ||-v<l> A] -> [||-v Γ ,, A].
  Proof.
    intros [S [h hA]].
    exists (fun Δ σ σ' => S Δ (↑ >> σ) (↑ >> σ') /\
      [Δ ||-<l> σ 0 ≅ σ' 0 : A[↑ >> σ]]).
    exact (VCtxCons h hA (fun _ _ _ => iff_refl _)).
  Qed.

  (** ** Conversion of the last type of a context *)

  (** A relation of [Γ ,, A] is one of [Γ' ,, A'] when [Γ] and [Γ']
      share a relation under which [A] and [A'] are reducibly
      convertible. *)
  Lemma VCtx_conv_snoc {l Γ Γ' A A' S S'} :
    VCtx Γ S -> VCtx Γ' S -> VCtx (Γ ,, A) S' ->
    (forall Δ σ σ', S Δ σ σ' -> [Δ ||-<l> A[σ] ≅ A'[σ']]) ->
    VCtx (Γ' ,, A') S'.
  Proof.
    intros h h' hS' hAA'.
    inversion hS' as [|Γ0 A0 l0 S0 S1 h0 hA0 hS0]; subst.
    assert (hA'A : forall Δ σ σ', S Δ σ σ' -> [Δ ||-<l> A'[σ] ≅ A[σ]])
      by (intros Δ σ σ' hσ;
          exact (RedTyEq_sym (hAA' _ _ _ (VCtx_refl_l h hσ)))).
    apply (VCtxCons (l := l) h').
    - intros Δ σ σ' hσ; exact (RedTyEq_trans (hA'A _ _ _ hσ) (hAA' _ _ _ hσ)).
    - intros Δ σ σ'; rewrite hS0, (VCtx_irrel h0 h); split.
      + intros [htl hhd]; split; [exact htl|].
        exact (RedTmEq_conv (hA'A _ _ _ htl) hhd).
      + intros [htl hhd]; split; [exact htl|].
        pose proof (VCtx_refl_l h htl) as htl'.
        apply (RedTmEq_level (RedTmEq_conv (hAA' _ _ _ htl') hhd)).
        apply (hA0 _ _ _); exact (proj2 (VCtx_irrel h0 h _ _ _) htl').
  Qed.

  Lemma VTyEq_ctx_conv {l Γ Γ' A B S} :
    VCtx Γ S -> VCtx Γ' S -> [Γ ||-v<l> A ≅ B] -> [Γ' ||-v<l> A ≅ B].
  Proof.
    intros h h' hAB; exists S; split; [exact h'|]; exact (VTyEq_at hAB h).
  Qed.

  Lemma VTmEq_ctx_conv {l Γ Γ' t u A S} :
    VCtx Γ S -> VCtx Γ' S -> [Γ ||-v<l> t ≅ u : A] -> [Γ' ||-v<l> t ≅ u : A].
  Proof.
    intros h h' htu; exists S; split; [exact h'|]; exact (VTmEq_at htu h).
  Qed.

End Structural.
