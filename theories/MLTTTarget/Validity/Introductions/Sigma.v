(** Validity of D5's Σ types: the Σ type of a valid domain and a
    codomain valid over it is valid, and so are the projections of
    valid terms of a Σ type, the code [cSig] of valid codes, and the
    η-expansion of a valid term of a Σ type. Then pairs: pairs of valid
    components, annotated by types valid-convertible to the Σ type's
    parts, are valid, and so are the β rules of the projections. The
    theorems are instances of LibLogRel's ValidityIntroSigmaProp.v,
    that for the code of ValidityIntroPiProp.v's lemma for codes, that
    for η of ValidityIntroSigmaEtaProp.v's, and those for pairs of
    ValidityIntroSigmaPairProp.v's.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Sigma.v at commit 9ca549d
    (SigValid, SigValidU, fstValid, sndValid, sigEtaValid; then
    pairFstValid, pairSndValid, pairCongValid). As for Π, D5's validity
    is not indexed by derivations, so the inversions validΣdom and
    validΣcod are not needed. Pairs take the annotations of D5's rule
    TermPairCong on each side, as abstractions do in Lambda.v, rather
    than the parts of their type.

    The file is D3's MLTTUniverses.Validity.Introductions.Sigma,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Irrelevance Neutral Transitivity.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Import
  Universe Sigma SigmaEta SigmaPair Codes.
From Loquat.MLTTTarget.LogicalRelation Require Import Reduction.
From Loquat.MLTTTarget.Validity Require Import Validity.
From Loquat.LibLogRel Require ValidityIntroPiProp ValidityIntroSigmaProp
  ValidityIntroSigmaEtaProp ValidityIntroSigmaPairProp.

Section Sigma.
  Context `{GenericTypingProperties}.

  (** The relation's laws that the library's lemmas take. *)

  Theorem VTyEq_sig {l Γ F F' G G'} :
    [Γ ||-v<l> F ≅ F'] -> [Γ ,, F ||-v<l> G ≅ G'] ->
    [Γ ||-v<l> tSig F G ≅ tSig F' G'].
  Proof.
    exact (ValidityIntroSigmaProp.VTyEq_sig_prop (Rel := tRel) (Prod := tProd) (Lam := tLambda)
      (App := tApp) (PLaws := PiLaws_term) (Sig := tSig) (Pair := tPair) (Fst := tFst)
      (Snd := tSnd) (Id := tId) (Refl := tRefl) (IdElim := tIdElim) (SILaws := SigIdLaws_term)
      RedTyEq RedTmEq
      (fun _ _ _ _ _ _ wfΓ hF hG => RedTyEq_sig wfΓ hF hG)).
  Qed.

  (** ** Projections *)

  Theorem VTmEq_fst {l Γ F G p p'} :
    [Γ ||-v<l> p ≅ p' : tSig F G] -> [Γ ||-v<l> tFst p ≅ tFst p' : F].
  Proof.
    exact (ValidityIntroSigmaProp.VTmEq_fst_prop (Rel := tRel) (Sig := tSig) (Pair := tPair)
      (Fst := tFst) (Snd := tSnd) (Id := tId) (Refl := tRefl) (IdElim := tIdElim)
      (SILaws := SigIdLaws_term) RedTyEq RedTmEq (fun _ _ _ _ _ _ h => RedTyEq_sig_dom h)
      (fun _ _ _ _ _ _ h => RedTmEq_fst h)).
  Qed.

  Theorem VTmEq_snd {l Γ F G p p'} :
    [Γ ||-v<l> p ≅ p' : tSig F G] ->
    [Γ ||-v<l> tSnd p ≅ tSnd p' : G[(tFst p)..]].
  Proof.
    exact (ValidityIntroSigmaProp.VTmEq_snd_prop (Rel := tRel) (Prod := tProd) (Lam := tLambda)
      (App := tApp) (PLaws := PiLaws_term) (Sig := tSig) (Pair := tPair) (Fst := tFst)
      (Snd := tSnd) (Id := tId) (Refl := tRefl) (IdElim := tIdElim) (SILaws := SigIdLaws_term)
      RedTyEq RedTmEq
      (fun _ _ _ _ _ _ _ _ hΣ hu => RedTyEq_sig_cod hΣ hu)
      (fun _ _ _ _ _ _ h => RedTmEq_fst h) (fun _ _ _ _ _ _ h => RedTmEq_snd h)).
  Qed.

  (** ** The code of Σ types *)

  Theorem VTmEq_cSig {l Γ j a a' b b'} :
    [Γ ||-v<l> a ≅ a' : U j] -> [Γ ,, tEl a ||-v<l> b ≅ b' : U j] -> j < l ->
    [Γ ||-v<l> cSig a b ≅ cSig a' b' : U j].
  Proof.
    exact (ValidityIntroPiProp.VTmEq_code_prod_prop (Rel := tRel) (Prod := tProd) (Lam := tLambda)
      (App := tApp) (PLaws := PiLaws_term) (Sort := tSort) (FLaws := FormerLaws_term) (El := tEl)
      cSig (fun _ _ _ => eq_refl) RedTyEq RedTmEq
      (fun _ _ _ wfΓ hj => RedTyEq_U wfΓ hj)
      (fun _ _ _ _ _ _ _ wfΓ hj ha hb => RedTmEq_cSig wfΓ hj ha hb)).
  Qed.

  (** η for pairs: the η-expansion of a valid term of a Σ type is
      valid-equal to it. The relation's η for pairs needs only the Σ
      type's reducibility, so no validity of its parts is assumed. *)
  Theorem VTmEq_pair_eta {l Γ F G p} :
    [Γ ||-v<l> p : tSig F G] ->
    [Γ ||-v<l> tPair F G (tFst p) (tSnd p) ≅ p : tSig F G].
  Proof.
    exact (ValidityIntroSigmaEtaProp.VTmEq_pair_eta_prop (Rel := tRel) (Sig := tSig) (Pair := tPair) (Fst := tFst)
      (Snd := tSnd) (Id := tId) (Refl := tRefl) (IdElim := tIdElim) (SILaws := SigIdLaws_term) RedTyEq RedTmEq
      (fun _ _ _ _ _ h => RedTmEq_pair_eta h)).
  Qed.

End Sigma.

Section SigmaPair.
  Context `{GenericTypingProperties}.

  (** The relation's laws that the library's lemmas take. *)
  Local Notation h_fst_beta := (fun _ _ _ _ _ _ _ tyA tyB tya tyb tya' h =>
    RedTmEq_redSubst h (redtm_fst_beta tyA tyB tya tyb) (redtm_refl tya')).

  (** ** Pairs *)

  Theorem VTmEq_pair {l Γ A A' A'' B B' B'' a a' b b'} :
    [Γ ||-v<l> A ≅ A'] -> [Γ ||-v<l> A ≅ A''] ->
    [Γ ,, A ||-v<l> B ≅ B'] -> [Γ ,, A ||-v<l> B ≅ B''] ->
    [Γ ||-v<l> a ≅ a' : A] -> [Γ ||-v<l> b ≅ b' : B[a..]] ->
    [Γ ||-v<l> tPair A' B' a b ≅ tPair A'' B'' a' b' : tSig A B].
  Proof.
    exact (ValidityIntroSigmaPairProp.VTmEq_pair_prop (Rel := tRel) (Prod := tProd)
      (Lam := tLambda) (App := tApp) (PLaws := PiLaws_term) (Sig := tSig) (Pair := tPair)
      (Fst := tFst) (Snd := tSnd) (Id := tId) (Refl := tRefl) (IdElim := tIdElim)
      (SILaws := SigIdLaws_term) RedTyEq RedTmEq (fun _ _ _ _ _ _ hF hG => VTyEq_sig hF hG)
      (fun _ _ _ _ _ _ wfΓ hF hG => RedTyEq_sig wfΓ hF hG)
      (fun _ _ _ _ _ _ _ _ _ _ hΣ ha hb => RedTmEq_pair hΣ ha hb)).
  Qed.

  (** ** β rules of the projections *)

  Theorem VTmEq_fst_beta {l Γ A B a b} :
    [Γ ,, A ||-v<l> B] -> [Γ ||-v<l> a : A] -> [Γ ||-v<l> b : B[a..]] ->
    [Γ ||-v<l> tFst (tPair A B a b) ≅ a : A].
  Proof.
    exact (ValidityIntroSigmaPairProp.VTmEq_fst_beta_prop (Rel := tRel) (Prod := tProd)
      (Lam := tLambda) (App := tApp) (PLaws := PiLaws_term) (Sig := tSig) (Pair := tPair)
      (Fst := tFst) (Snd := tSnd) (Id := tId) (Refl := tRefl) (IdElim := tIdElim)
      (SILaws := SigIdLaws_term) RedTyEq RedTmEq h_fst_beta).
  Qed.

  Theorem VTmEq_snd_beta {l Γ A B a b} :
    [Γ ,, A ||-v<l> B] -> [Γ ||-v<l> a : A] -> [Γ ||-v<l> b : B[a..]] ->
    [Γ ||-v<l> tSnd (tPair A B a b) ≅ b : B[(tFst (tPair A B a b))..]].
  Proof.
    exact (ValidityIntroSigmaPairProp.VTmEq_snd_beta_prop (Rel := tRel) (Prod := tProd)
      (Lam := tLambda) (App := tApp) (PLaws := PiLaws_term) (Sig := tSig) (Pair := tPair)
      (Fst := tFst) (Snd := tSnd) (Id := tId) (Refl := tRefl) (IdElim := tIdElim)
      (SILaws := SigIdLaws_term) RedTyEq RedTmEq h_fst_beta
      (fun _ _ _ _ _ _ _ tyA tyB tya tyb tyb' h =>
        RedTmEq_redSubst h (redtm_snd_beta tyA tyB tya tyb) (redtm_refl tyb'))).
  Qed.

End SigmaPair.
