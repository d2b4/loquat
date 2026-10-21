(** Validity of D5's eliminator of identity types: substituting valid
    terms into a motive valid over the context of J gives a valid type,
    J maps valid arguments to valid results, and its β rule is valid.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Id.v at commit 9ca549d
    (substIdElimMotive, IdElimValid, IdElimReflValid). D5's validity is
    homogeneous in contexts, so the right motive's typing over the
    right context comes from replacing the last two types of the
    motive's context ([VCtx_conv_snoc]) rather than from heterogeneous
    validity.

    The file is D3's MLTTUniverses.Validity.Introductions.IdElim,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def,
    MLTTTarget.LogicalRelation.Escape, .Irrelevance, .Reduction,
    MLTTTarget.LogicalRelation.Introductions.Id, .IdElim,
    MLTTTarget.Validity.Validity, .Properties, .Structural,
    .Substitution, MLTTTarget.Validity.Introductions.Id.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape
  Irrelevance Reduction.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Import
  Id IdElim.
From Loquat.MLTTTarget.Validity Require Import Validity Properties
  Structural Substitution.
From Loquat.MLTTTarget.Validity.Introductions Require Import Id.

Section IdElim.
  Context `{GenericTypingProperties}.

  Lemma subst_scons2 (P e y : term) (σ : nat -> term) :
    P[e .: y..][σ] = P[e[σ] .: (y[σ] .: σ)].
  Proof. now bsimpl. Qed.

  Lemma subst_upup_scons2 (P e y : term) (σ : nat -> term) :
    P[up_term_term (up_term_term σ)][e .: y..] = P[e .: (y .: σ)].
  Proof. now bsimpl. Qed.

  Lemma subst_idElimMotiveCtx {Γ Δ A x σ} :
    (tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0))[up_term_term σ] =
    tId A[σ]⟨@wk1 Δ A[σ]⟩ x[σ]⟨@wk1 Δ A[σ]⟩ (tRel 0).
  Proof. now bsimpl. Qed.

  (** Related substitutions extended by reducibly equal heads are
      related by the context of J's motive. *)
  Lemma VCtx_scons2 {l Γ A x S S1 S2 Δ σ σ' z z' f f'} :
    VCtx (Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)) S2 ->
    VCtx (Γ ,, A) S1 -> VCtx Γ S -> S Δ σ σ' ->
    [Δ ||-<l> z ≅ z' : A[σ]] -> [Δ ||-<l> f ≅ f' : tId A[σ] x[σ] z] ->
    S2 Δ (f .: (z .: σ)) (f' .: (z' .: σ')).
  Proof.
    intros h2 h1 h hσ hz hf.
    apply (VCtx_scons (l := l) h2 h1 (VCtx_scons h1 h hσ hz)).
    replace (tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0))[z .: σ]
      with (tId A[σ] x[σ] z) by (now bsimpl).
    exact hf.
  Qed.

  (** The relations of the context of J's motive. *)
  Lemma VCtx_idElimMotive_inv {Γ A B S2} :
    VCtx (Γ ,, A ,, B) S2 ->
    exists S1 S, VCtx (Γ ,, A) S1 /\ VCtx Γ S.
  Proof.
    intros h2; inversion h2 as [|Γ0 B0 l0 S1 S2' h1 hB hS2]; subst.
    inversion h1 as [|Γ0 A0 l0' S S1' h hA hS1]; subst.
    exists S1, S; exact (conj h1 h).
  Qed.

  Theorem VTyEq_idElimMotive_subst {l Γ A x P P' y y' e e'} :
    [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) ||-v<l> P ≅ P'] ->
    [Γ ||-v<l> y ≅ y' : A] -> [Γ ||-v<l> e ≅ e' : tId A x y] ->
    [Γ ||-v<l> P[e .: y..] ≅ P'[e' .: y'..]].
  Proof.
    intros [S2 [h2 hP]] hy he.
    destruct (VCtx_idElimMotive_inv h2) as [S1 [S [h1 h]]].
    exists S; split; [exact h|]; intros Δ σ σ' hσ.
    rewrite 2!subst_scons2; apply hP.
    exact (VCtx_scons2 h2 h1 h hσ (proj2 (VTmEq_at hy h _ _ _ hσ))
      (proj2 (VTmEq_at he h _ _ _ hσ))).
  Qed.

  Theorem VTmEq_IdElim {l Γ A A' x x' P P' hr hr' y y' e e'} :
    [Γ ||-v<l> A ≅ A'] -> [Γ ||-v<l> x ≅ x' : A] ->
    [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) ||-v<l> P ≅ P'] ->
    [Γ ||-v<l> hr ≅ hr' : P[tRefl A x .: x..]] -> [Γ ||-v<l> y ≅ y' : A] ->
    [Γ ||-v<l> e ≅ e' : tId A x y] ->
    [Γ ||-v<l> tIdElim A x P hr y e ≅ tIdElim A' x' P' hr' y' e' : P[e .: y..]].
  Proof.
    intros hA hx hP hhr hy he.
    pose proof (VTyEq_idElimMotive_subst (VTyEq_refl_l hP)
      (VTmEq_trans hy (VTmEq_sym hy)) (VTmEq_trans he (VTmEq_sym he))) as hPe.
    destruct (VTyEq_ctx hP) as [S2 h2].
    destruct (VCtx_idElimMotive_inv h2) as [S1 [S [h1 h]]].
    (** The right motive over the right context. *)
    pose proof (VCtx_conv_snoc h h h1 (VTyEq_at hA h)) as h1'.
    assert (h2' :
      VCtx (Γ ,, A' ,, tId A'⟨@wk1 Γ A'⟩ x'⟨@wk1 Γ A'⟩ (tRel 0)) S2).
    { apply (VCtx_conv_snoc (l := l) h1 h1' h2).
      intros Δ σ σ' hσ.
      inversion h1 as [|Γ0 A0 l0 S0 S1' h0 hA0 hS1]; subst.
      destruct (proj1 (hS1 _ _ _) hσ) as [htl hhd].
      rewrite (VCtx_irrel h0 h) in htl.
      replace (tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0))[σ]
        with (tId A[↑ >> σ] x[↑ >> σ] (σ 0)) by (now bsimpl).
      replace (tId A'⟨@wk1 Γ A'⟩ x'⟨@wk1 Γ A'⟩ (tRel 0))[σ']
        with (tId A'[↑ >> σ'] x'[↑ >> σ'] (σ' 0)) by (now bsimpl).
      apply (RedTyEq_Id (VTyEq_at hA h _ _ _ htl)
        (proj2 (VTmEq_at hx h _ _ _ htl))).
      exact (RedTmEq_level hhd (VTyEq_at (VTyEq_refl_l hA) h _ _ _
        (VCtx_refl_l h htl))). }
    pose proof (VTyEq_ctx_conv h2 h2' (VTyEq_refl_l (VTyEq_sym hP))) as hP'.
    exists S; split; [exact h|]; intros Δ σ σ' hσ.
    split; [exact (VTyEq_at hPe h _ _ _ hσ)|].
    (** The motives under the substitutions. *)
    destruct (VCtx_up h2 h1 (proj2 (VCtx_up h1 h hσ))) as [_ hup].
    destruct (escape_RedTyEq (VTyEq_at hP h2 _ _ _ hup)) as [[tyP _ cPP']].
    pose proof (VCtx_refl_l h (VCtx_sym h hσ)) as hσ'.
    destruct (VCtx_up h2' h1' (proj2 (VCtx_up h1' h hσ'))) as [_ hup'].
    destruct (escape_RedTyEq (VTyEq_at hP' h2' _ _ _ hup')) as [[tyP' _ _]].
    rewrite (subst_idElimMotiveCtx (Δ := Δ)) in tyP, cPP'.
    rewrite (subst_idElimMotiveCtx (Δ := Δ)) in tyP'.
    destruct (VTmEq_at hhr h _ _ _ hσ) as [_ hhrσ].
    rewrite subst_scons2, <- subst_upup_scons2 in hhrσ |- *; cbn.
    apply (RedTmEq_IdElim (VTyEq_at hA h _ _ _ hσ)
      (proj2 (VTmEq_at hx h _ _ _ hσ)) tyP tyP' cPP'); [|exact hhrσ
      |exact (proj2 (VTmEq_at hy h _ _ _ hσ))
      |exact (proj2 (VTmEq_at he h _ _ _ hσ))].
    intros z z' f f' hz hf; rewrite 2!subst_upup_scons2.
    exact (VTyEq_at hP h2 _ _ _ (VCtx_scons2 h2 h1 h hσ hz hf)).
  Qed.

  (** The β rule of J. *)
  Theorem VTmEq_IdElim_refl {l Γ A A' x y z P hr} :
    [Γ ||-v<l> A ≅ A'] -> [Γ ||-v<l> x ≅ y : A] -> [Γ ||-v<l> x ≅ z : A] ->
    [Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0) ||-v<l> P] ->
    [Γ ||-v<l> hr : P[tRefl A x .: x..]] ->
    [Γ ||-v<l> tIdElim A x P hr y (tRefl A' z) ≅ hr : P[tRefl A' z .: y..]].
  Proof.
    intros hA hxy hxz hP hhr.
    pose proof (VTyEq_idElimMotive_subst hP hxy (VTmEq_refl hA hxz)) as hPeq.
    pose proof (VTmEq_conv (VTyEq_sym hPeq) hhr) as hhr'.
    destruct (VTyEq_ctx hP) as [S2 h2].
    destruct (VCtx_idElimMotive_inv h2) as [S1 [S [h1 h]]].
    exists S; split; [exact h|]; intros Δ σ σ' hσ.
    destruct (VTmEq_at hhr' h _ _ _ hσ) as [hPσ hhrσ']; split; [exact hPσ|].
    (** Typing at the left substitution. *)
    pose proof (VCtx_refl_l h hσ) as hσσ.
    destruct (VCtx_up h2 h1 (proj2 (VCtx_up h1 h hσσ))) as [_ hup].
    destruct (escape_RedTyEq (VTyEq_at hP h2 _ _ _ hup)) as [[tyP _ _]].
    rewrite (subst_idElimMotiveCtx (Δ := Δ)) in tyP.
    destruct (escape_RedTyEq (VTyEq_at hA h _ _ _ hσσ)) as [[tyA tyA' cA]].
    destruct (escape_RedTmEq (proj2 (VTmEq_at hxy h _ _ _ hσσ)))
      as [[tyx tyy cxy]].
    destruct (escape_RedTmEq (proj2 (VTmEq_at hxz h _ _ _ hσσ)))
      as [[_ tyz cxz]].
    destruct (escape_RedTmEq (proj2 (VTmEq_at hhr h _ _ _ hσσ)))
      as [[tyhr _ _]].
    destruct (escape_RedTmEq hhrσ') as [[_ tyhr' _]].
    rewrite subst_scons2, <- subst_upup_scons2 in tyhr.
    eapply RedTmEq_redSubst; [exact hhrσ'| |apply redtm_refl, tyhr'].
    rewrite subst_scons2, <- subst_upup_scons2; cbn.
    exact (redtm_idElimRefl tyA tyx tyP tyhr tyy tyA' tyz cA cxy cxz).
  Qed.

End IdElim.
