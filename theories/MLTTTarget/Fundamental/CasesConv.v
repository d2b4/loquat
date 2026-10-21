(** The cases of D5's fundamental lemma for conversion of types and of
    terms but those of Σ, identity types and codes: congruences, the
    computation rules of decoding and of the eliminators of functions,
    natural numbers and the empty type, η for functions, and the
    equivalence rules.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Fundamental.v at commit 9ca549d (FundTyEqPiCong to
    FundTmEqEmptyElimCong, FundTmEqRefl to FundTmEqTrans). The cases
    for decoding are new with D3's universes.

    The file is D3's MLTTUniverses.Fundamental.CasesConv, unchanged but
    for its imports, which give D5's terms and judgments.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.Validity.Validity, .Structural,
    MLTTTarget.Validity.Introductions.Universe, .Pi, .Lambda, .Eta,
    .Nat, .Empty, .Sigma, .Id, .Decoding,
    MLTTTarget.Fundamental.Definitions, Stdlib.

    License: MIT. *)

From Stdlib Require Import Lia.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.Validity Require Import Validity Structural.
From Loquat.MLTTTarget.Validity.Introductions Require Import Universe
  Pi Lambda Eta Nat Empty Sigma Id Decoding.
From Loquat.MLTTTarget.Fundamental Require Import Definitions.

Section CasesConv.
  Context `{GenericTypingProperties}.

  (** ** Conversion of types *)

  Lemma FundTyEqPiCong {Γ A B C D} :
    FundTy Γ A -> FundTyEq Γ A B -> FundTyEq (Γ ,, A) C D ->
    FundTyEq Γ (tProd A C) (tProd B D).
  Proof.
    intros _ [l1 hAB] [l2 hCD]; exists (l1 + l2); apply VTyEq_prod; fund_up.
  Qed.

  Lemma FundTyEqSigCong {Γ A B C D} :
    FundTy Γ A -> FundTyEq Γ A B -> FundTyEq (Γ ,, A) C D ->
    FundTyEq Γ (tSig A C) (tSig B D).
  Proof.
    intros _ [l1 hAB] [l2 hCD]; exists (l1 + l2); apply VTyEq_sig; fund_up.
  Qed.

  Lemma FundTyEqIdCong {Γ A A' x x' y y'} :
    FundTyEq Γ A A' -> FundTmEq Γ A x x' -> FundTmEq Γ A y y' ->
    FundTyEq Γ (tId A x y) (tId A' x' y').
  Proof.
    intros [l1 hA] [l2 hx] [l3 hy]; exists (l1 + l2 + l3).
    apply VTyEq_Id; fund_up.
  Qed.

  Lemma FundTyEqRefl {Γ A} : FundTy Γ A -> FundTyEq Γ A A.
  Proof. now intros. Qed.

  Lemma FundTyEqElCong {Γ l a a'} :
    FundTmEq Γ (U l) a a' -> FundTyEq Γ (tEl a) (tEl a').
  Proof. intros [l' ha]; exists l; exact (VTyEq_El ha). Qed.

  Lemma FundTyEqElU {Γ l j} :
    FundCon Γ -> j < l -> FundTyEq Γ (tEl (cU l j)) (U j).
  Proof. intros hΓ hj; exists l; exact (VTyEq_El_cU hΓ hj). Qed.

  Lemma FundTyEqElNat {Γ l} : FundCon Γ -> FundTyEq Γ (tEl (cNat l)) tNat.
  Proof. intros hΓ; exists 0; exact (VTyEq_El_cNat hΓ). Qed.

  Lemma FundTyEqElEmpty {Γ l} :
    FundCon Γ -> FundTyEq Γ (tEl (cEmpty l)) tEmpty.
  Proof. intros hΓ; exists 0; exact (VTyEq_El_cEmpty hΓ). Qed.

  Lemma FundTyEqElProd {Γ l a b} :
    FundTm Γ (U l) a -> FundTm (Γ ,, tEl a) (U l) b ->
    FundTyEq Γ (tEl (cProd a b)) (tProd (tEl a) (tEl b)).
  Proof.
    intros [l1 ha] [l2 hb]; exists l.
    apply (VTyEq_El_cProd (l := l1 + l2)); fund_up.
  Qed.

  Lemma FundTyEqElSig {Γ l a b} :
    FundTm Γ (U l) a -> FundTm (Γ ,, tEl a) (U l) b ->
    FundTyEq Γ (tEl (cSig a b)) (tSig (tEl a) (tEl b)).
  Proof.
    intros [l1 ha] [l2 hb]; exists l.
    apply (VTyEq_El_cSig (l := l1 + l2)); fund_up.
  Qed.

  Lemma FundTyEqElId {Γ l a x y} :
    FundTm Γ (U l) a -> FundTm Γ (tEl a) x -> FundTm Γ (tEl a) y ->
    FundTyEq Γ (tEl (cId a x y)) (tId (tEl a) x y).
  Proof.
    intros [l1 ha] [l2 hx] [l3 hy]; exists l.
    exact (VTyEq_El_cId ha (VTmEq_El_level ha hx) (VTmEq_El_level ha hy)).
  Qed.

  Lemma FundTyEqElLift {Γ l a} :
    FundTm Γ (U l) a -> FundTyEq Γ (tEl (cLift a)) (tEl a).
  Proof. intros [l1 ha]; exists l; exact (VTyEq_El_lift ha). Qed.

  Lemma FundTyEqSym {Γ A B} : FundTyEq Γ A B -> FundTyEq Γ B A.
  Proof. intros [l h]; exists l; exact (VTyEq_sym h). Qed.

  Lemma FundTyEqTrans {Γ A B C} :
    FundTyEq Γ A B -> FundTyEq Γ B C -> FundTyEq Γ A C.
  Proof. intros [l1 h1] [l2 h2]; exists l1; exact (VTyEq_trans h1 h2). Qed.

  (** ** Conversion of terms: functions and natural numbers *)

  Lemma FundTmEqBRed {Γ a t A B} :
    FundTy Γ A -> FundTm (Γ ,, A) B t -> FundTm Γ A a ->
    FundTmEq Γ B[a..] (tApp (tLambda A t) a) t[a..].
  Proof.
    intros _ [l1 ht] [l2 ha]; exists (l1 + l2); apply VTmEq_beta; fund_up.
  Qed.

  Lemma FundTmEqAppCong {Γ a b f g A B} :
    FundTmEq Γ (tProd A B) f g -> FundTmEq Γ A a b ->
    FundTmEq Γ B[a..] (tApp f a) (tApp g b).
  Proof.
    intros [l1 hf] [l2 ha]; exists (l1 + l2); eapply VTmEq_app; fund_up.
  Qed.

  Lemma FundTmEqLambdaCong {Γ t u A A' A'' B} :
    FundTy Γ A -> FundTyEq Γ A A' -> FundTyEq Γ A A'' ->
    FundTmEq (Γ ,, A) B t u ->
    FundTmEq Γ (tProd A B) (tLambda A' t) (tLambda A'' u).
  Proof.
    intros _ [l1 hA'] [l2 hA''] [l3 htu]; exists (l1 + l2 + l3).
    apply VTmEq_lam; fund_up.
  Qed.

  Lemma FundTmEqFunEta {Γ f A B} :
    FundTm Γ (tProd A B) f -> FundTmEq Γ (tProd A B) (tLambda A (eta_expand f)) f.
  Proof. intros [l hf]; exists l; exact (VTmEq_eta hf). Qed.

  Lemma FundTmEqSuccCong {Γ n n'} :
    FundTmEq Γ tNat n n' -> FundTmEq Γ tNat (tSucc n) (tSucc n').
  Proof. intros [l hn]; exists l; exact (VTmEq_succ hn). Qed.

  Lemma FundTmEqNatElimCong {Γ P P' hz hz' hs hs' n n'} :
    FundTyEq (Γ ,, tNat) P P' -> FundTmEq Γ P[tZero..] hz hz' ->
    FundTmEq Γ (elimSuccHypTy P) hs hs' -> FundTmEq Γ tNat n n' ->
    FundTmEq Γ P[n..] (tNatElim P hz hs n) (tNatElim P' hz' hs' n').
  Proof.
    intros [l1 hP] [l2 hz''] [l3 hs''] [l4 hn]; exists (l1 + l2 + l3 + l4).
    apply VTmEq_natElim; fund_up.
  Qed.

  Lemma FundTmEqNatElimZero {Γ P hz hs} :
    FundTy (Γ ,, tNat) P -> FundTm Γ P[tZero..] hz ->
    FundTm Γ (elimSuccHypTy P) hs ->
    FundTmEq Γ P[tZero..] (tNatElim P hz hs tZero) hz.
  Proof.
    intros [l1 hP] [l2 hz'] [l3 hs']; exists (l1 + l2 + l3).
    apply VTmEq_natElim_zero; fund_up.
  Qed.

  Lemma FundTmEqNatElimSucc {Γ P hz hs n} :
    FundTy (Γ ,, tNat) P -> FundTm Γ P[tZero..] hz ->
    FundTm Γ (elimSuccHypTy P) hs -> FundTm Γ tNat n ->
    FundTmEq Γ P[(tSucc n)..] (tNatElim P hz hs (tSucc n))
      (tApp (tApp hs n) (tNatElim P hz hs n)).
  Proof.
    intros [l1 hP] [l2 hz'] [l3 hs'] [l4 hn]; exists (l1 + l2 + l3 + l4).
    apply VTmEq_natElim_succ; fund_up.
  Qed.

  Lemma FundTmEqEmptyElimCong {Γ P P' e e'} :
    FundTyEq (Γ ,, tEmpty) P P' -> FundTmEq Γ tEmpty e e' ->
    FundTmEq Γ P[e..] (tEmptyElim P e) (tEmptyElim P' e').
  Proof.
    intros [l1 hP] [l2 he]; exists (l1 + l2); apply VTmEq_emptyElim; fund_up.
  Qed.

  (** ** Conversion of terms: the equivalence rules *)

  Lemma FundTmEqRefl {Γ t A} : FundTm Γ A t -> FundTmEq Γ A t t.
  Proof. now intros. Qed.

  Lemma FundTmEqConv {Γ t t' A B} :
    FundTmEq Γ A t t' -> FundTyEq Γ A B -> FundTmEq Γ B t t'.
  Proof.
    intros [l1 ht] [l2 hAB]; exists l2.
    exact (VTmEq_conv (VTyEq_sym hAB) ht).
  Qed.

  Lemma FundTmEqSym {Γ t t' A} : FundTmEq Γ A t t' -> FundTmEq Γ A t' t.
  Proof. intros [l h]; exists l; exact (VTmEq_sym h). Qed.

  Lemma FundTmEqTrans {Γ t t' t'' A} :
    FundTmEq Γ A t t' -> FundTmEq Γ A t' t'' -> FundTmEq Γ A t t''.
  Proof.
    intros [l1 h1] [l2 h2]; exists (l1 + l2).
    apply (VTmEq_trans (u := t')); fund_up.
  Qed.
End CasesConv.
