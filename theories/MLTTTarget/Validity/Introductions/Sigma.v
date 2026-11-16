(** Validity of D5's Σ types: the Σ type of a valid domain and a
    codomain valid over it is valid, and so are the projections of
    valid terms of a Σ type and the code [cSig] of valid codes. The
    theorems are instances of LibLogRel's ValidityIntroSigmaProp.v, and
    that for the code of ValidityIntroPiProp.v's lemma for codes.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Sigma.v at commit 9ca549d
    (SigValid, SigValidU, fstValid, sndValid). As for Π, D5's validity
    is not indexed by derivations, so the inversions validΣdom and
    validΣcod are not needed.

    The file is D3's MLTTUniverses.Validity.Introductions.Sigma,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Irrelevance
  Conversion Symmetry Transitivity Weakening.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Import
  Universe Sigma Codes.
From Loquat.MLTTTarget.Validity Require Import Validity.
From Loquat.LibLogRel Require ValidityIntroPiProp ValidityIntroSigmaProp.

Section Sigma.
  Context `{GenericTypingProperties}.

  (** The relation's laws that the library's lemmas take. *)
  Local Notation h_level := (fun _ _ _ _ _ _ h h' => RedTmEq_level h h').
  Local Notation h_refl_l := (fun _ _ _ _ h => RedTyEq_refl_l h).
  Local Notation h_tysym := (fun _ _ _ _ h => RedTyEq_sym h).
  Local Notation h_tmsym := (fun _ _ _ _ _ h => RedTmEq_sym h).
  Local Notation h_tmtrans := (fun _ _ _ _ _ _ h h' => RedTmEq_trans h h').
  Local Notation h_conv := (fun _ _ _ _ _ _ _ h h' => RedTmEq_conv h h').
  Local Notation h_wk := (fun _ _ _ _ _ _ ρ w h => RedTmEq_wk ρ w h).

  Theorem VTyEq_sig {l Γ F F' G G'} :
    [Γ ||-v<l> F ≅ F'] -> [Γ ,, F ||-v<l> G ≅ G'] ->
    [Γ ||-v<l> tSig F G ≅ tSig F' G'].
  Proof.
    exact (ValidityIntroSigmaProp.VTyEq_sig_prop (Rel := tRel) (Prod := tProd) (Lam := tLambda)
      (App := tApp) (PLaws := PiLaws_term) (Sig := tSig) (Pair := tPair) (Fst := tFst)
      (Snd := tSnd) (Id := tId) (Refl := tRefl) (IdElim := tIdElim) (SILaws := SigIdLaws_term)
      RedTyEq RedTmEq h_level h_refl_l h_wk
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
      RedTyEq RedTmEq h_level h_refl_l h_tysym h_tmsym h_tmtrans h_conv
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
      cSig (fun _ _ => eq_refl) (fun _ _ _ => eq_refl) RedTyEq RedTmEq h_level h_refl_l h_wk
      (fun _ _ _ wfΓ hj => RedTyEq_U wfΓ hj)
      (fun _ _ _ _ _ _ _ wfΓ hj ha hb => RedTmEq_cSig wfΓ hj ha hb)).
  Qed.

End Sigma.
