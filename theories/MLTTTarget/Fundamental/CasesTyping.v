(** The cases of D5's fundamental lemma for well-formed contexts, types
    and typed terms: each rule's conclusion is valid when its premises
    are, at a level above theirs.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Fundamental.v at commit 9ca549d (FundConNil to FundTmConv).
    The cases for codes, decoding and lifts are new with D3's universes.

    The file is D3's MLTTUniverses.Fundamental.CasesTyping, unchanged but
    for its imports, which give D5's terms and judgments.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.Validity.Validity, .Structural,
    MLTTTarget.Validity.Introductions.Universe, .Var, .Pi, .Lambda,
    .Nat, .Empty, .Sigma, .SigmaPair, .Id, .IdElim, .Decoding,
    MLTTTarget.Fundamental.Definitions, Stdlib.

    License: MIT. *)

From Stdlib Require Import Lia.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.Validity Require Import Validity Structural.
From Loquat.MLTTTarget.Validity.Introductions Require Import Universe
  Var Pi Lambda Nat Empty Sigma SigmaPair Id IdElim Decoding.
From Loquat.MLTTTarget.Fundamental Require Import Definitions.

Section CasesTyping.
  Context `{GenericTypingProperties}.

  (** ** Contexts *)

  Lemma FundConNil : FundCon ε.
  Proof. exact valid_empty. Qed.

  Lemma FundConCons {Γ A} : FundCon Γ -> FundTy Γ A -> FundCon (Γ ,, A).
  Proof. intros _ [l hA]; exact (VCtx_snoc hA). Qed.

  (** ** Types *)

  Lemma FundTyU {Γ l} : FundCon Γ -> FundTy Γ (U l).
  Proof. intros hΓ; exists (S l); apply VTyEq_U; [exact hΓ|lia]. Qed.

  Lemma FundTyPi {Γ A B} :
    FundTy Γ A -> FundTy (Γ ,, A) B -> FundTy Γ (tProd A B).
  Proof.
    intros [l1 hA] [l2 hB]; exists (l1 + l2); apply VTyEq_prod; fund_up.
  Qed.

  Lemma FundTyNat {Γ} : FundCon Γ -> FundTy Γ tNat.
  Proof. intros hΓ; exists 0; exact (VTyEq_nat hΓ). Qed.

  Lemma FundTyEmpty {Γ} : FundCon Γ -> FundTy Γ tEmpty.
  Proof. intros hΓ; exists 0; exact (VTyEq_empty hΓ). Qed.

  Lemma FundTySig {Γ A B} :
    FundTy Γ A -> FundTy (Γ ,, A) B -> FundTy Γ (tSig A B).
  Proof.
    intros [l1 hA] [l2 hB]; exists (l1 + l2); apply VTyEq_sig; fund_up.
  Qed.

  Lemma FundTyId {Γ A x y} :
    FundTy Γ A -> FundTm Γ A x -> FundTm Γ A y -> FundTy Γ (tId A x y).
  Proof.
    intros [l1 hA] [l2 hx] [l3 hy]; exists (l1 + l2 + l3).
    apply VTyEq_Id; fund_up.
  Qed.

  Lemma FundTyEl {Γ l a} : FundTm Γ (U l) a -> FundTy Γ (tEl a).
  Proof. intros [l' ha]; exists l; exact (VTyEq_El ha). Qed.

  (** ** Terms *)

  Lemma FundTmVar {Γ n A} :
    FundCon Γ -> in_ctx Γ n A -> FundTm Γ A (tRel n).
  Proof. exact VTmEq_var. Qed.

  Lemma FundTmLambda {Γ A B t} :
    FundTy Γ A -> FundTm (Γ ,, A) B t -> FundTm Γ (tProd A B) (tLambda A t).
  Proof.
    intros [l1 hA] [l2 ht]; exists (l1 + l2); apply VTmEq_lam; fund_up.
  Qed.

  Lemma FundTmApp {Γ f a A B} :
    FundTm Γ (tProd A B) f -> FundTm Γ A a -> FundTm Γ B[a..] (tApp f a).
  Proof.
    intros [l1 hf] [l2 ha]; exists (l1 + l2); eapply VTmEq_app; fund_up.
  Qed.

  Lemma FundTmZero {Γ} : FundCon Γ -> FundTm Γ tNat tZero.
  Proof. intros hΓ; exists 0; exact (VTmEq_zero hΓ). Qed.

  Lemma FundTmSucc {Γ n} : FundTm Γ tNat n -> FundTm Γ tNat (tSucc n).
  Proof. intros [l hn]; exists l; exact (VTmEq_succ hn). Qed.

  Lemma FundTmNatElim {Γ P hz hs n} :
    FundTy (Γ ,, tNat) P -> FundTm Γ P[tZero..] hz ->
    FundTm Γ (elimSuccHypTy P) hs -> FundTm Γ tNat n ->
    FundTm Γ P[n..] (tNatElim P hz hs n).
  Proof.
    intros [l1 hP] [l2 hz'] [l3 hs'] [l4 hn]; exists (l1 + l2 + l3 + l4).
    apply VTmEq_natElim; fund_up.
  Qed.

  Lemma FundTmEmptyElim {Γ P e} :
    FundTy (Γ ,, tEmpty) P -> FundTm Γ tEmpty e ->
    FundTm Γ P[e..] (tEmptyElim P e).
  Proof.
    intros [l1 hP] [l2 he]; exists (l1 + l2); apply VTmEq_emptyElim; fund_up.
  Qed.

  Lemma FundTmPair {Γ A B a b} :
    FundTy Γ A -> FundTy (Γ ,, A) B -> FundTm Γ A a -> FundTm Γ B[a..] b ->
    FundTm Γ (tSig A B) (tPair A B a b).
  Proof.
    intros [l1 hA] [l2 hB] [l3 ha] [l4 hb]; exists (l1 + l2 + l3 + l4).
    apply VTmEq_pair; fund_up.
  Qed.

  Lemma FundTmFst {Γ A B p} : FundTm Γ (tSig A B) p -> FundTm Γ A (tFst p).
  Proof. intros [l hp]; exists l; exact (VTmEq_fst hp). Qed.

  Lemma FundTmSnd {Γ A B p} :
    FundTm Γ (tSig A B) p -> FundTm Γ B[(tFst p)..] (tSnd p).
  Proof. intros [l hp]; exists l; exact (VTmEq_snd hp). Qed.

  Lemma FundTmRefl {Γ A x} :
    FundTy Γ A -> FundTm Γ A x -> FundTm Γ (tId A x x) (tRefl A x).
  Proof.
    intros [l1 hA] [l2 hx]; exists (l1 + l2); apply VTmEq_refl; fund_up.
  Qed.

  Lemma FundTmIdElim {Γ A x P hr y e} :
    FundTy Γ A -> FundTm Γ A x ->
    FundTy (Γ ,, A ,, tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)) P ->
    FundTm Γ P[tRefl A x .: x..] hr -> FundTm Γ A y -> FundTm Γ (tId A x y) e ->
    FundTm Γ P[e .: y..] (tIdElim A x P hr y e).
  Proof.
    intros [l1 hA] [l2 hx] [l3 hP] [l4 hhr] [l5 hy] [l6 he].
    exists (l1 + l2 + l3 + l4 + l5 + l6); apply VTmEq_IdElim; fund_up.
  Qed.

  (** ** Codes *)

  Lemma FundTmcU {Γ l j} : FundCon Γ -> j < l -> FundTm Γ (U l) (cU l j).
  Proof. intros hΓ hj; exists (S l); apply VTmEq_cU; [exact hΓ|lia|lia]. Qed.

  Lemma FundTmcNat {Γ l} : FundCon Γ -> FundTm Γ (U l) (cNat l).
  Proof. intros hΓ; exists (S l); apply VTmEq_cNat; [exact hΓ|lia]. Qed.

  Lemma FundTmcEmpty {Γ l} : FundCon Γ -> FundTm Γ (U l) (cEmpty l).
  Proof. intros hΓ; exists (S l); apply VTmEq_cEmpty; [exact hΓ|lia]. Qed.

  Lemma FundTmcProd {Γ l a b} :
    FundTm Γ (U l) a -> FundTm (Γ ,, tEl a) (U l) b ->
    FundTm Γ (U l) (cProd a b).
  Proof.
    intros [l1 ha] [l2 hb]; exists (S l + l1 + l2).
    apply VTmEq_cProd; [fund_up|fund_up|lia].
  Qed.

  Lemma FundTmcSig {Γ l a b} :
    FundTm Γ (U l) a -> FundTm (Γ ,, tEl a) (U l) b ->
    FundTm Γ (U l) (cSig a b).
  Proof.
    intros [l1 ha] [l2 hb]; exists (S l + l1 + l2).
    apply VTmEq_cSig; [fund_up|fund_up|lia].
  Qed.

  Lemma FundTmcId {Γ l a x y} :
    FundTm Γ (U l) a -> FundTm Γ (tEl a) x -> FundTm Γ (tEl a) y ->
    FundTm Γ (U l) (cId a x y).
  Proof.
    intros [l1 ha] [l2 hx] [l3 hy]; exists (S l + l1).
    apply VTmEq_cId; [fund_up|exact (VTmEq_El_level ha hx)
      |exact (VTmEq_El_level ha hy)|lia].
  Qed.

  Lemma FundTmcLift {Γ l a} : FundTm Γ (U l) a -> FundTm Γ (U (S l)) (cLift a).
  Proof.
    intros [l1 ha]; exists (S (S l)); eapply VTmEq_cLift; [lia|exact ha].
  Qed.

  (** ** Conversion *)

  Lemma FundTmConv {Γ t A B} :
    FundTm Γ A t -> FundTyEq Γ A B -> FundTm Γ B t.
  Proof.
    intros [l1 ht] [l2 hAB]; exists l2.
    exact (VTmEq_conv (VTyEq_sym hAB) ht).
  Qed.
End CasesTyping.
