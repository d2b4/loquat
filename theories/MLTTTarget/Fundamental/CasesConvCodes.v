(** The cases of D5's fundamental lemma for conversion of codes: the
    congruences of the codes of Π, Σ and identity types and of lifts,
    and the computation of the lift of each code.

    Source: Written here, for D3's universes; LogRel-Coq (Adjedj,
    Lennon-Bertrand, Maillard, Pédrot and Pujet, Martin-Löf à la Coq,
    CPP 2024), file theories/Fundamental.v at commit 9ca549d, gives the
    shape of the cases (FundTmEqPiCong for its Russell universe).

    The file is D3's MLTTUniverses.Fundamental.CasesConvCodes, unchanged but
    for its imports, which give D5's terms and judgments.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.Validity.Validity, .Structural,
    MLTTTarget.Validity.Introductions.Universe, .Pi, .Sigma, .Id,
    .LiftCodes, MLTTTarget.Fundamental.Definitions, Stdlib.

    License: MIT. *)

From Stdlib Require Import Lia.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.Validity Require Import Validity Structural.
From Loquat.MLTTTarget.Validity.Introductions Require Import Universe
  Pi Sigma Id LiftCodes.
From Loquat.MLTTTarget.Fundamental Require Import Definitions.

Section CasesConvCodes.
  Context `{GenericTypingProperties}.

  (** ** Congruences *)

  Lemma FundTmEqcProdCong {Γ l a a' b b'} :
    FundTm Γ (U l) a -> FundTmEq Γ (U l) a a' ->
    FundTmEq (Γ ,, tEl a) (U l) b b' ->
    FundTmEq Γ (U l) (cProd a b) (cProd a' b').
  Proof.
    intros _ [l1 ha] [l2 hb]; exists (S l + l1 + l2).
    apply VTmEq_cProd; [fund_up|fund_up|lia].
  Qed.

  Lemma FundTmEqcSigCong {Γ l a a' b b'} :
    FundTm Γ (U l) a -> FundTmEq Γ (U l) a a' ->
    FundTmEq (Γ ,, tEl a) (U l) b b' ->
    FundTmEq Γ (U l) (cSig a b) (cSig a' b').
  Proof.
    intros _ [l1 ha] [l2 hb]; exists (S l + l1 + l2).
    apply VTmEq_cSig; [fund_up|fund_up|lia].
  Qed.

  Lemma FundTmEqcIdCong {Γ l a a' x x' y y'} :
    FundTmEq Γ (U l) a a' -> FundTmEq Γ (tEl a) x x' ->
    FundTmEq Γ (tEl a) y y' ->
    FundTmEq Γ (U l) (cId a x y) (cId a' x' y').
  Proof.
    intros [l1 ha] [l2 hx] [l3 hy]; exists (S l + l1).
    apply VTmEq_cId; [fund_up|exact (VTmEq_El_level ha hx)
      |exact (VTmEq_El_level ha hy)|lia].
  Qed.

  Lemma FundTmEqcLiftCong {Γ l a a'} :
    FundTmEq Γ (U l) a a' -> FundTmEq Γ (U (S l)) (cLift a) (cLift a').
  Proof.
    intros [l1 ha]; exists (S (S l)); eapply VTmEq_cLift; [lia|exact ha].
  Qed.

  (** ** Lifts of codes *)

  Lemma FundTmEqcLiftU {Γ l j} :
    FundCon Γ -> j < l -> FundTmEq Γ (U (S l)) (cLift (cU l j)) (cU (S l) j).
  Proof.
    intros hΓ hj; exists (S (S l)); apply VTmEq_cLift_cU; [exact hΓ|lia|lia].
  Qed.

  Lemma FundTmEqcLiftNat {Γ l} :
    FundCon Γ -> FundTmEq Γ (U (S l)) (cLift (cNat l)) (cNat (S l)).
  Proof.
    intros hΓ; exists (S (S l)); apply VTmEq_cLift_cNat; [exact hΓ|lia].
  Qed.

  Lemma FundTmEqcLiftEmpty {Γ l} :
    FundCon Γ -> FundTmEq Γ (U (S l)) (cLift (cEmpty l)) (cEmpty (S l)).
  Proof.
    intros hΓ; exists (S (S l)); apply VTmEq_cLift_cEmpty; [exact hΓ|lia].
  Qed.

  Lemma FundTmEqcLiftProd {Γ l a b} :
    FundTm Γ (U l) a -> FundTm (Γ ,, tEl a) (U l) b ->
    FundTmEq Γ (U (S l)) (cLift (cProd a b)) (cProd (cLift a) (cLift b)).
  Proof.
    intros [l1 ha] [l2 hb]; exists (S (S l) + l1 + l2).
    apply VTmEq_cLift_cProd; [fund_up|fund_up|lia].
  Qed.

  Lemma FundTmEqcLiftSig {Γ l a b} :
    FundTm Γ (U l) a -> FundTm (Γ ,, tEl a) (U l) b ->
    FundTmEq Γ (U (S l)) (cLift (cSig a b)) (cSig (cLift a) (cLift b)).
  Proof.
    intros [l1 ha] [l2 hb]; exists (S (S l) + l1 + l2).
    apply VTmEq_cLift_cSig; [fund_up|fund_up|lia].
  Qed.

  Lemma FundTmEqcLiftId {Γ l a x y} :
    FundTm Γ (U l) a -> FundTm Γ (tEl a) x -> FundTm Γ (tEl a) y ->
    FundTmEq Γ (U (S l)) (cLift (cId a x y)) (cId (cLift a) x y).
  Proof.
    intros [l1 ha] [l2 hx] [l3 hy]; exists (S (S l) + l1).
    apply VTmEq_cLift_cId; [fund_up|exact (VTmEq_El_level ha hx)
      |exact (VTmEq_El_level ha hy)|lia].
  Qed.
End CasesConvCodes.
