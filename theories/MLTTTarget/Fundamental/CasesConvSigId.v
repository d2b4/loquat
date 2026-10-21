(** The cases of D5's fundamental lemma for conversion of terms of Σ
    and identity types: the congruences of pairs, projections,
    reflexivity and J, the β rules of the projections and of J, and η
    for Σ types.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Fundamental.v at commit 9ca549d (FundTmEqPairCong to
    FundTmEqIdElimRefl).

    The file is D3's MLTTUniverses.Fundamental.CasesConvSigId, unchanged but
    for its imports, which give D5's terms and judgments.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.Validity.Validity, .Structural,
    MLTTTarget.Validity.Introductions.Sigma, .SigmaPair, .SigmaEta,
    .Id, .IdElim, MLTTTarget.Fundamental.Definitions, Stdlib.

    License: MIT. *)

From Stdlib Require Import Lia.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.Validity Require Import Validity Structural.
From Loquat.MLTTTarget.Validity.Introductions Require Import Sigma
  SigmaPair SigmaEta Id IdElim.
From Loquat.MLTTTarget.Fundamental Require Import Definitions.

Section CasesConvSigId.
  Context `{GenericTypingProperties}.

  (** ** Σ types *)

  Lemma FundTmEqPairCong {Γ A A' A'' B B' B'' a a' b b'} :
    FundTy Γ A -> FundTyEq Γ A A' -> FundTyEq Γ A A'' ->
    FundTyEq (Γ ,, A) B B' -> FundTyEq (Γ ,, A) B B'' ->
    FundTmEq Γ A a a' -> FundTmEq Γ B[a..] b b' ->
    FundTmEq Γ (tSig A B) (tPair A' B' a b) (tPair A'' B'' a' b').
  Proof.
    intros _ [l1 hA'] [l2 hA''] [l3 hB'] [l4 hB''] [l5 ha] [l6 hb].
    exists (l1 + l2 + l3 + l4 + l5 + l6); apply VTmEq_pair; fund_up.
  Qed.

  Lemma FundTmEqPairEta {Γ A B p} :
    FundTm Γ (tSig A B) p ->
    FundTmEq Γ (tSig A B) (tPair A B (tFst p) (tSnd p)) p.
  Proof. intros [l hp]; exists l; exact (VTmEq_pair_eta hp). Qed.

  Lemma FundTmEqFstCong {Γ A B p p'} :
    FundTmEq Γ (tSig A B) p p' -> FundTmEq Γ A (tFst p) (tFst p').
  Proof. intros [l hp]; exists l; exact (VTmEq_fst hp). Qed.

  Lemma FundTmEqFstBeta {Γ A B a b} :
    FundTy Γ A -> FundTy (Γ ,, A) B -> FundTm Γ A a -> FundTm Γ B[a..] b ->
    FundTmEq Γ A (tFst (tPair A B a b)) a.
  Proof.
    intros _ [l1 hB] [l2 ha] [l3 hb]; exists (l1 + l2 + l3).
    apply VTmEq_fst_beta; fund_up.
  Qed.

  Lemma FundTmEqSndCong {Γ A B p p'} :
    FundTmEq Γ (tSig A B) p p' -> FundTmEq Γ B[(tFst p)..] (tSnd p) (tSnd p').
  Proof. intros [l hp]; exists l; exact (VTmEq_snd hp). Qed.

  Lemma FundTmEqSndBeta {Γ A B a b} :
    FundTy Γ A -> FundTy (Γ ,, A) B -> FundTm Γ A a -> FundTm Γ B[a..] b ->
    FundTmEq Γ B[(tFst (tPair A B a b))..] (tSnd (tPair A B a b)) b.
  Proof.
    intros _ [l1 hB] [l2 ha] [l3 hb]; exists (l1 + l2 + l3).
    apply VTmEq_snd_beta; fund_up.
  Qed.

  (** ** Identity types *)

  Lemma FundTmEqReflCong {Γ A A' x x'} :
    FundTyEq Γ A A' -> FundTmEq Γ A x x' ->
    FundTmEq Γ (tId A x x) (tRefl A x) (tRefl A' x').
  Proof.
    intros [l1 hA] [l2 hx]; exists (l1 + l2); apply VTmEq_refl; fund_up.
  Qed.

  Lemma FundTmEqIdElim {Γ A A' x x' P P' hr hr' y y' e e'} :
    FundTy Γ A -> FundTm Γ A x -> FundTyEq Γ A A' -> FundTmEq Γ A x x' ->
    FundTyEq (Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)) P P' ->
    FundTmEq Γ P[tRefl A x .: x..] hr hr' -> FundTmEq Γ A y y' ->
    FundTmEq Γ (tId A x y) e e' ->
    FundTmEq Γ P[e .: y..] (tIdElim A x P hr y e) (tIdElim A' x' P' hr' y' e').
  Proof.
    intros _ _ [l1 hA] [l2 hx] [l3 hP] [l4 hhr] [l5 hy] [l6 he].
    exists (l1 + l2 + l3 + l4 + l5 + l6); apply VTmEq_IdElim; fund_up.
  Qed.

  Lemma FundTmEqIdElimRefl {Γ A x P hr y A' z} :
    FundTy Γ A -> FundTm Γ A x ->
    FundTy (Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)) P ->
    FundTm Γ P[tRefl A x .: x..] hr -> FundTm Γ A y -> FundTy Γ A' ->
    FundTm Γ A z -> FundTyEq Γ A A' -> FundTmEq Γ A x y -> FundTmEq Γ A x z ->
    FundTmEq Γ P[tRefl A' z .: y..] (tIdElim A x P hr y (tRefl A' z)) hr.
  Proof.
    intros _ _ [l1 hP] [l2 hhr] _ _ _ [l3 hA] [l4 hxy] [l5 hxz].
    exists (l1 + l2 + l3 + l4 + l5); apply VTmEq_IdElim_refl; fund_up.
  Qed.
End CasesConvSigId.
