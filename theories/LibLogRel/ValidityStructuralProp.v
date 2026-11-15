(** Structural properties of validity for the Prop-valued logical
    relations of D3 and D5, generic over the terms and over the
    relation: any relation of the context serves ([VTyEq_at_prop],
    [VTmEq_at_prop]), valid convertibility and equality are symmetric
    and transitive and hold at every higher level, terms valid at a type
    are valid at any type valid-convertible to it ([VTmEq_conv_prop]), a
    valid type extends a valid context ([VCtx_snoc_prop]), and the last
    type of a context may be replaced by a valid-convertible one
    ([VCtx_conv_snoc_prop]). The relation's laws are hypotheses, which
    each system proves of its own relation.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), files
    theories/Validity/Irrelevance.v (irrelevanceSubst, symValidTy and
    the symmetry, transitivity and conversion of valid judgments),
    theories/Validity/Properties.v and theories/Validity/Validity.v
    (validSnoc) at commit 9ca549d. Moved here from D3's
    Validity/Structural.v and its copy in MLTTTarget, with the terms and
    the relation made parameters.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import JudgmentNotations ValidityProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws.
Import UnscopedNotations.

Section ValidityStructuralProp.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term} {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {SLaws : SubstitutionLaws term}
    `{ta : tag} `{!WfContext term ta}.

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
  Hypothesis ty_trans : forall {l l' Γ A B C},
    RedTyEq l Γ A B -> RedTyEq l' Γ B C -> RedTyEq l Γ A C.
  Hypothesis ty_cumu : forall {l l' Γ A B}, l <= l' -> RedTyEq l Γ A B -> RedTyEq l' Γ A B.
  Hypothesis tm_cumu : forall {l l' Γ t u A},
    l <= l' -> RedTmEq l Γ t u A A -> RedTmEq l' Γ t u A A.

  Local Notation VCtx := (VCtx RedTyEq RedTmEq).
  Local Notation VCtxOk := (VCtxOk RedTyEq RedTmEq).
  Local Notation VTyEq := (VTyEq RedTyEq RedTmEq).
  Local Notation VTmEq := (VTmEq RedTyEq RedTmEq).
  Local Notation irrel := (VCtx_irrel_prop RedTyEq RedTmEq (@tm_level) (@ty_refl_l)).
  Local Notation csym := (VCtx_sym_prop RedTyEq RedTmEq (@ty_sym) (@tm_sym) (@tm_conv)).
  Local Notation crefl := (VCtx_refl_l_prop RedTyEq RedTmEq (@ty_sym) (@tm_sym) (@tm_trans) (@tm_conv)).

  (** ** Any relation of the context serves *)

  Lemma VTyEq_at_prop {l Γ A B S} :
    VTyEq l Γ A B -> VCtx Γ S ->
    forall Δ σ σ', S Δ σ σ' -> RedTyEq l Δ A[σ] B[σ'].
  Proof.
    intros [S0 [h0 hAB]] h Δ σ σ' hσ.
    exact (hAB _ _ _ (proj2 (irrel h0 h _ _ _) hσ)).
  Qed.

  Lemma VTmEq_at_prop {l Γ t u A S} :
    VTmEq l Γ t u A -> VCtx Γ S ->
    forall Δ σ σ', S Δ σ σ' ->
      RedTyEq l Δ A[σ] A[σ'] /\ RedTmEq l Δ t[σ] u[σ'] A[σ] A[σ].
  Proof.
    intros [S0 [h0 htu]] h Δ σ σ' hσ.
    exact (htu _ _ _ (proj2 (irrel h0 h _ _ _) hσ)).
  Qed.

  Lemma VTyEq_ctx_prop {l Γ A B} : VTyEq l Γ A B -> VCtxOk Γ.
  Proof. intros [S [h _]]; exists S; exact h. Qed.

  Lemma VTmEq_ctx_prop {l Γ t u A} : VTmEq l Γ t u A -> VCtxOk Γ.
  Proof. intros [S [h _]]; exists S; exact h. Qed.

  (** The type of valid terms is valid. *)
  Lemma VTmEq_ty_prop {l Γ t u A} : VTmEq l Γ t u A -> VTyEq l Γ A A.
  Proof.
    intros [S [h htu]]; exists S; split; [exact h|].
    intros Δ σ σ' hσ; exact (proj1 (htu _ _ _ hσ)).
  Qed.

  (** ** Symmetry and transitivity *)

  Lemma VTyEq_sym_prop {l Γ A B} : VTyEq l Γ A B -> VTyEq l Γ B A.
  Proof.
    intros [S [h hAB]]; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    exact (ty_sym (hAB _ _ _ (csym h hσ))).
  Qed.

  Lemma VTyEq_trans_prop {l l' Γ A B C} :
    VTyEq l Γ A B -> VTyEq l' Γ B C -> VTyEq l Γ A C.
  Proof.
    intros [S [h hAB]] hBC; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    exact (ty_trans (hAB _ _ _ hσ) (VTyEq_at_prop hBC h _ _ _ (crefl h (csym h hσ)))).
  Qed.

  Lemma VTyEq_refl_l_prop {l Γ A B} : VTyEq l Γ A B -> VTyEq l Γ A A.
  Proof. intros h; exact (VTyEq_trans_prop h (VTyEq_sym_prop h)). Qed.

  Lemma VTmEq_sym_prop {l Γ t u A} : VTmEq l Γ t u A -> VTmEq l Γ u t A.
  Proof.
    intros [S [h htu]]; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    destruct (htu _ _ _ hσ) as [hA _], (htu _ _ _ (csym h hσ)) as [_ ht].
    split; [exact hA|exact (tm_conv hA (tm_sym ht))].
  Qed.

  Lemma VTmEq_trans_prop {l Γ t u v A} :
    VTmEq l Γ t u A -> VTmEq l Γ u v A -> VTmEq l Γ t v A.
  Proof.
    intros [S [h htu]] huv; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    destruct (htu _ _ _ hσ) as [hA ht], (VTmEq_at_prop huv h _ _ _ (crefl h (csym h hσ))) as [_ hu].
    split; [exact hA|exact (tm_trans ht (tm_conv hA hu))].
  Qed.

  (** ** Levels and conversion *)

  Lemma VTyEq_cumu_prop {l l' Γ A B} : l <= l' -> VTyEq l Γ A B -> VTyEq l' Γ A B.
  Proof.
    intros hl [S [h hAB]]; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    exact (ty_cumu hl (hAB _ _ _ hσ)).
  Qed.

  Lemma VTmEq_cumu_prop {l l' Γ t u A} : l <= l' -> VTmEq l Γ t u A -> VTmEq l' Γ t u A.
  Proof.
    intros hl [S [h htu]]; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    destruct (htu _ _ _ hσ) as [hA ht].
    exact (conj (ty_cumu hl hA) (tm_cumu hl ht)).
  Qed.

  (** Terms valid at a type are valid at a type valid-convertible to
      it, at the level of the latter. *)
  Lemma VTmEq_conv_prop {l l' Γ t u A B} : VTyEq l Γ A B -> VTmEq l' Γ t u B -> VTmEq l Γ t u A.
  Proof.
    intros hAB htu; destruct (VTyEq_refl_l_prop hAB) as [S [h hA]].
    exists S; split; [exact h|]; intros Δ σ σ' hσ; split; [exact (hA _ _ _ hσ)|].
    exact (tm_conv (VTyEq_at_prop hAB h _ _ _ (crefl h hσ)) (proj2 (VTmEq_at_prop htu h _ _ _ hσ))).
  Qed.

  (** ** Context extension *)

  Lemma VCtx_snoc_prop {l Γ A} : VTyEq l Γ A A -> VCtxOk (A :: Γ).
  Proof.
    intros [S [h hA]].
    exists (fun Δ σ σ' => S Δ (↑ >> σ) (↑ >> σ') /\ RedTmEq l Δ (σ 0) (σ' 0) A[↑ >> σ] A[↑ >> σ]).
    exact (VCtxCons RedTyEq RedTmEq h hA (fun _ _ _ => iff_refl _)).
  Qed.

  (** ** Conversion of the last type of a context *)

  (** A relation of [A :: Γ] is one of [A' :: Γ'] when [Γ] and [Γ']
      share a relation under which [A] and [A'] are reducibly
      convertible. *)
  Lemma VCtx_conv_snoc_prop {l Γ Γ' A A' S S'} :
    VCtx Γ S -> VCtx Γ' S -> VCtx (A :: Γ) S' ->
    (forall Δ σ σ', S Δ σ σ' -> RedTyEq l Δ A[σ] A'[σ']) ->
    VCtx (A' :: Γ') S'.
  Proof.
    intros h h' hS' hAA'.
    inversion hS' as [|Γ0 A0 l0 S0 S1 h0 hA0 hS0]; subst.
    assert (hA'A : forall Δ σ σ', S Δ σ σ' -> RedTyEq l Δ A'[σ] A[σ])
      by (intros Δ σ σ' hσ; exact (ty_sym (hAA' _ _ _ (crefl h hσ)))).
    apply (VCtxCons (l := l) RedTyEq RedTmEq h').
    - intros Δ σ σ' hσ; exact (ty_trans (hA'A _ _ _ hσ) (hAA' _ _ _ hσ)).
    - intros Δ σ σ'; rewrite hS0, (irrel h0 h); split.
      + intros [htl hhd]; split; [exact htl|].
        exact (tm_conv (hA'A _ _ _ htl) hhd).
      + intros [htl hhd]; split; [exact htl|].
        pose proof (crefl h htl) as htl'.
        apply (tm_level (tm_conv (hAA' _ _ _ htl') hhd)).
        apply (hA0 _ _ _); exact (proj2 (irrel h0 h _ _ _) htl').
  Qed.

  Lemma VTyEq_ctx_conv_prop {l Γ Γ' A B S} :
    VCtx Γ S -> VCtx Γ' S -> VTyEq l Γ A B -> VTyEq l Γ' A B.
  Proof. intros h h' hAB; exists S; split; [exact h'|]; exact (VTyEq_at_prop hAB h). Qed.

  Lemma VTmEq_ctx_conv_prop {l Γ Γ' t u A S} :
    VCtx Γ S -> VCtx Γ' S -> VTmEq l Γ t u A -> VTmEq l Γ' t u A.
  Proof. intros h h' htu; exists S; split; [exact h'|]; exact (VTmEq_at_prop htu h). Qed.

End ValidityStructuralProp.
