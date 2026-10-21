(** The cases of D5's fundamental lemma for binary sums: the type and
    its congruence, the injections, the eliminator and its β rules, the
    code of sums, and the decoding and lift of that code.

    Source: Written here, in the form of D5's
    MLTTTarget.Fundamental.CasesTyping, .CasesConv and .CasesConvCodes
    (D3's, following LogRel-Coq at commit 9ca549d, file
    theories/Fundamental.v), for the validity of
    MLTTTarget.Validity.Introductions.Sum, .SumElim and
    .CodesUnitBoolSum.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.Validity.Validity, .Structural,
    MLTTTarget.Validity.Introductions.Universe, .Sum, .SumElim,
    .CodesUnitBoolSum, MLTTTarget.Fundamental.Definitions, Stdlib.

    License: MIT. *)

From Stdlib Require Import Lia.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.Validity Require Import Validity Structural.
From Loquat.MLTTTarget.Validity.Introductions Require Import Universe
  Sum SumElim CodesUnitBoolSum.
From Loquat.MLTTTarget.Fundamental Require Import Definitions.

Section CasesSum.
  Context `{GenericTypingProperties}.

  (** ** Types *)

  Lemma FundTySum {Γ A B} :
    FundTy Γ A -> FundTy Γ B -> FundTy Γ (tSum A B).
  Proof.
    intros [l1 hA] [l2 hB]; exists (l1 + l2); apply VTyEq_sum; fund_up.
  Qed.

  Lemma FundTyEqSumCong {Γ A A' B B'} :
    FundTyEq Γ A A' -> FundTyEq Γ B B' -> FundTyEq Γ (tSum A B) (tSum A' B').
  Proof.
    intros [l1 hA] [l2 hB]; exists (l1 + l2); apply VTyEq_sum; fund_up.
  Qed.

  (** ** Terms *)

  Lemma FundTmInl {Γ A B a} :
    FundTy Γ A -> FundTy Γ B -> FundTm Γ A a ->
    FundTm Γ (tSum A B) (tInl A B a).
  Proof.
    intros [l1 hA] [l2 hB] [l3 ha]; exists (l1 + l2 + l3).
    apply VTmEq_inl; fund_up.
  Qed.

  Lemma FundTmInr {Γ A B b} :
    FundTy Γ A -> FundTy Γ B -> FundTm Γ B b ->
    FundTm Γ (tSum A B) (tInr A B b).
  Proof.
    intros [l1 hA] [l2 hB] [l3 hb]; exists (l1 + l2 + l3).
    apply VTmEq_inr; fund_up.
  Qed.

  Lemma FundTmSumElim {Γ A B P hl hr s} :
    FundTy Γ A -> FundTy Γ B -> FundTy (Γ ,, tSum A B) P ->
    FundTm (Γ ,, A) P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑ hl ->
    FundTm (Γ ,, B) P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑ hr ->
    FundTm Γ (tSum A B) s -> FundTm Γ P[s..] (tSumElim A B P hl hr s).
  Proof.
    intros [l1 hA] [l2 hB] [l3 hP] [l4 hhl] [l5 hhr] [l6 hs].
    exists (l1 + l2 + l3 + l4 + l5 + l6); apply VTmEq_sumElim; fund_up.
  Qed.

  (** ** Codes *)

  Lemma FundTmcSum {Γ l a b} :
    FundTm Γ (U l) a -> FundTm Γ (U l) b -> FundTm Γ (U l) (cSum a b).
  Proof.
    intros [l1 ha] [l2 hb]; exists (S l + l1 + l2).
    apply VTmEq_cSum; [fund_up|fund_up|lia].
  Qed.

  (** ** Decoding *)

  Lemma FundTyEqElSum {Γ l a b} :
    FundTm Γ (U l) a -> FundTm Γ (U l) b ->
    FundTyEq Γ (tEl (cSum a b)) (tSum (tEl a) (tEl b)).
  Proof.
    intros [l1 ha] [l2 hb]; exists l.
    apply (VTyEq_El_cSum (l := l1 + l2)); fund_up.
  Qed.

  (** ** Conversion of terms *)

  Lemma FundTmEqInlCong {Γ A A' B B' a a'} :
    FundTyEq Γ A A' -> FundTyEq Γ B B' -> FundTmEq Γ A a a' ->
    FundTmEq Γ (tSum A B) (tInl A B a) (tInl A' B' a').
  Proof.
    intros [l1 hA] [l2 hB] [l3 ha]; exists (l1 + l2 + l3).
    apply VTmEq_inl; fund_up.
  Qed.

  Lemma FundTmEqInrCong {Γ A A' B B' b b'} :
    FundTyEq Γ A A' -> FundTyEq Γ B B' -> FundTmEq Γ B b b' ->
    FundTmEq Γ (tSum A B) (tInr A B b) (tInr A' B' b').
  Proof.
    intros [l1 hA] [l2 hB] [l3 hb]; exists (l1 + l2 + l3).
    apply VTmEq_inr; fund_up.
  Qed.

  Lemma FundTmEqSumElimCong {Γ A A' B B' P P' hl hl' hr hr' s s'} :
    FundTy Γ A -> FundTy Γ B -> FundTyEq Γ A A' -> FundTyEq Γ B B' ->
    FundTyEq (Γ ,, tSum A B) P P' ->
    FundTmEq (Γ ,, A) P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑ hl hl' ->
    FundTmEq (Γ ,, B) P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑ hr hr' ->
    FundTmEq Γ (tSum A B) s s' ->
    FundTmEq Γ P[s..] (tSumElim A B P hl hr s) (tSumElim A' B' P' hl' hr' s').
  Proof.
    intros _ _ [l1 hA] [l2 hB] [l3 hP] [l4 hhl] [l5 hhr] [l6 hs].
    exists (l1 + l2 + l3 + l4 + l5 + l6); apply VTmEq_sumElim; fund_up.
  Qed.

  Lemma FundTmEqSumElimInl {Γ A B P hl hr A' B' a} :
    FundTy Γ A -> FundTy Γ B -> FundTy (Γ ,, tSum A B) P ->
    FundTm (Γ ,, A) P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑ hl ->
    FundTm (Γ ,, B) P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑ hr ->
    FundTy Γ A' -> FundTy Γ B' -> FundTyEq Γ A A' -> FundTyEq Γ B B' ->
    FundTm Γ A a ->
    FundTmEq Γ P[(tInl A' B' a)..] (tSumElim A B P hl hr (tInl A' B' a))
      hl[a..].
  Proof.
    intros _ _ [l3 hP] [l4 hhl] [l5 hhr] _ _ [l1 hA] [l2 hB] [l6 ha].
    exists (l1 + l2 + l3 + l4 + l5 + l6); apply VTmEq_sumElim_inl; fund_up.
  Qed.

  Lemma FundTmEqSumElimInr {Γ A B P hl hr A' B' b} :
    FundTy Γ A -> FundTy Γ B -> FundTy (Γ ,, tSum A B) P ->
    FundTm (Γ ,, A) P[tInl A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑ hl ->
    FundTm (Γ ,, B) P[tInr A⟨↑⟩ B⟨↑⟩ (tRel 0)]⇑ hr ->
    FundTy Γ A' -> FundTy Γ B' -> FundTyEq Γ A A' -> FundTyEq Γ B B' ->
    FundTm Γ B b ->
    FundTmEq Γ P[(tInr A' B' b)..] (tSumElim A B P hl hr (tInr A' B' b))
      hr[b..].
  Proof.
    intros _ _ [l3 hP] [l4 hhl] [l5 hhr] _ _ [l1 hA] [l2 hB] [l6 hb].
    exists (l1 + l2 + l3 + l4 + l5 + l6); apply VTmEq_sumElim_inr; fund_up.
  Qed.

  (** ** Conversion of codes *)

  Lemma FundTmEqcSumCong {Γ l a a' b b'} :
    FundTmEq Γ (U l) a a' -> FundTmEq Γ (U l) b b' ->
    FundTmEq Γ (U l) (cSum a b) (cSum a' b').
  Proof.
    intros [l1 ha] [l2 hb]; exists (S l + l1 + l2).
    apply VTmEq_cSum; [fund_up|fund_up|lia].
  Qed.

  Lemma FundTmEqcLiftSum {Γ l a b} :
    FundTm Γ (U l) a -> FundTm Γ (U l) b ->
    FundTmEq Γ (U (S l)) (cLift (cSum a b)) (cSum (cLift a) (cLift b)).
  Proof.
    intros [l1 ha] [l2 hb]; exists (S (S l) + l1 + l2).
    apply VTmEq_cLift_cSum; [fund_up|fund_up|lia].
  Qed.

End CasesSum.
