(** Validity of D5's pairs: pairs of valid components, annotated by
    types valid-convertible to the Σ type's parts, are valid, and so
    are the β rules of the projections. The theorems are instances of
    LibLogRel's ValidityIntroSigmaPairProp.v.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Sigma.v at commit 9ca549d
    (pairFstValid, pairSndValid, pairCongValid). Pairs take the
    annotations of D5's rule TermPairCong on each side, as abstractions
    do in Lambda.v, rather than the parts of their type.

    The file is D3's MLTTUniverses.Validity.Introductions.SigmaPair,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape Reduction
  Irrelevance Conversion Neutral Symmetry Transitivity Weakening.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Import
  Sigma SigmaPair.
From Loquat.MLTTTarget.Validity Require Import Validity.
From Loquat.MLTTTarget.Validity.Introductions Require Import Sigma.
From Loquat.LibLogRel Require ValidityIntroSigmaPairProp.

Section SigmaPair.
  Context `{GenericTypingProperties}.

  (** The relation's laws that the library's lemmas take. *)
  Local Notation h_level := (fun _ _ _ _ _ _ h h' => RedTmEq_level h h').
  Local Notation h_refl_l := (fun _ _ _ _ h => RedTyEq_refl_l h).
  Local Notation h_tysym := (fun _ _ _ _ h => RedTyEq_sym h).
  Local Notation h_tmsym := (fun _ _ _ _ _ h => RedTmEq_sym h).
  Local Notation h_tmtrans := (fun _ _ _ _ _ _ h h' => RedTmEq_trans h h').
  Local Notation h_conv := (fun _ _ _ _ _ _ _ h h' => RedTmEq_conv h h').
  Local Notation h_tytrans := (fun _ _ _ _ _ _ h h' => RedTyEq_trans h h').
  Local Notation h_wk := (fun _ _ _ _ _ _ ρ w h => RedTmEq_wk ρ w h).
  Local Notation h_escty := (fun _ _ _ _ h => escape_RedTyEq h).
  Local Notation h_esctm := (fun _ _ _ _ _ h => escape_RedTmEq h).
  Local Notation h_var0 := (fun _ _ _ _ h c t => RedTmEq_var0 h c t).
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
      (SILaws := SigIdLaws_term) RedTyEq RedTmEq h_level h_refl_l h_tysym h_tmsym h_tmtrans
      h_conv h_tytrans h_wk (fun _ _ _ _ _ _ hF hG => VTyEq_sig hF hG)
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
      (SILaws := SigIdLaws_term) RedTyEq RedTmEq h_level h_refl_l h_tysym h_tmsym h_tmtrans
      h_conv h_wk h_escty h_esctm h_var0 h_fst_beta).
  Qed.

  Theorem VTmEq_snd_beta {l Γ A B a b} :
    [Γ ,, A ||-v<l> B] -> [Γ ||-v<l> a : A] -> [Γ ||-v<l> b : B[a..]] ->
    [Γ ||-v<l> tSnd (tPair A B a b) ≅ b : B[(tFst (tPair A B a b))..]].
  Proof.
    exact (ValidityIntroSigmaPairProp.VTmEq_snd_beta_prop (Rel := tRel) (Prod := tProd)
      (Lam := tLambda) (App := tApp) (PLaws := PiLaws_term) (Sig := tSig) (Pair := tPair)
      (Fst := tFst) (Snd := tSnd) (Id := tId) (Refl := tRefl) (IdElim := tIdElim)
      (SILaws := SigIdLaws_term) RedTyEq RedTmEq h_level h_refl_l h_tysym h_tmsym h_tmtrans
      h_conv h_tytrans h_wk h_escty h_esctm h_var0 h_fst_beta
      (fun _ _ _ _ _ _ _ tyA tyB tya tyb tyb' h =>
        RedTmEq_redSubst h (redtm_snd_beta tyA tyB tya tyb) (redtm_refl tyb'))).
  Qed.

End SigmaPair.
