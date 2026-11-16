(** Validity of D5's codes of universes and of the computation rules of
    decoding: the code [cU j k] is valid, and the decoding of each code
    D5 shares with D3 is valid-convertible to the type it names.

    Source: Written here. LogRel-Coq's universes are à la Russell and
    have no decoding; the proofs follow its use of weak-head expansion
    for computation rules (theories/Validity/Introductions/Nat.v at
    commit 9ca549d, natElimZeroValid). The theorems are instances of
    LibLogRel's ValidityIntroDecodingProp, at D5's terms and relation.

    The file is D3's MLTTUniverses.Validity.Introductions.Decoding,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape
  Irrelevance Conversion Neutral Symmetry Transitivity Weakening.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Import
  Universe Codes.
From Loquat.MLTTTarget.Validity Require Import Validity Expansion.
From Loquat.MLTTTarget.Validity.Introductions Require Import
  Universe Nat Empty Pi Sigma Id.
From Loquat.LibLogRel Require ValidityIntroDecodingProp.

Section Decoding.
  Context `{GenericTypingProperties}.

  (** The relation's laws that the library's lemmas take. *)
  Local Notation h_level := (fun _ _ _ _ _ _ h h' => RedTmEq_level h h').
  Local Notation h_refl_l := (fun _ _ _ _ h => RedTyEq_refl_l h).
  Local Notation h_tysym := (fun _ _ _ _ h => RedTyEq_sym h).
  Local Notation h_tmsym := (fun _ _ _ _ _ h => RedTmEq_sym h).
  Local Notation h_tmtrans := (fun _ _ _ _ _ _ h h' => RedTmEq_trans h h').
  Local Notation h_conv := (fun _ _ _ _ _ _ _ h h' => RedTmEq_conv h h').
  Local Notation h_wk := (fun _ _ _ _ _ _ ρ w h => RedTmEq_wk ρ w h).
  Local Notation h_escty := (fun _ _ _ _ h => escape_RedTyEq h).
  Local Notation h_esctm := (fun _ _ _ _ _ h => escape_RedTmEq h).
  Local Notation h_var0 := (fun _ _ _ _ h c t => RedTmEq_var0 h c t).

  (** The validity of the decodings and of a reduction on the left. *)
  Local Notation v_El := (fun _ _ _ _ _ h => VTyEq_El h).
  Local Notation v_red := (fun _ _ _ _ _ _ h hAB hr => VTyEq_red_l h hAB hr).

  Theorem VTmEq_cU {l Γ j k} :
    [||-v Γ] -> k < j -> j < l -> [Γ ||-v<l> cU j k : U j].
  Proof.
    exact (ValidityIntroDecodingProp.VTmEq_code_U_prop (Sort := tSort)
      (FLaws := FormerLaws_term) cU (fun _ _ _ => eq_refl) RedTyEq RedTmEq
      (fun _ _ _ w hj => RedTyEq_U w hj) (fun _ _ _ _ w hk hj => RedTmEq_cU w hk hj)).
  Qed.

  (** ** Decoding of codes without parts *)

  Theorem VTyEq_El_cU {Γ j k} :
    [||-v Γ] -> k < j -> [Γ ||-v<j> tEl (cU j k) ≅ U k].
  Proof.
    exact (ValidityIntroDecodingProp.VTyEq_El_code_U_prop (Sort := tSort)
      (FLaws := FormerLaws_term) (El := tEl) cU (fun _ _ => eq_refl) (fun _ _ _ => eq_refl)
      (fun _ _ _ w hk => redty_elU w hk) RedTyEq RedTmEq
      (fun _ _ _ h hj => VTyEq_U h hj) v_red).
  Qed.

  Theorem VTyEq_El_cNat {l Γ j} :
    [||-v Γ] -> [Γ ||-v<l> tEl (cNat j) ≅ tNat].
  Proof.
    exact (ValidityIntroDecodingProp.VTyEq_El_code_Nat_prop (El := tEl) (Nat := tNat) cNat
      (fun _ _ => eq_refl) (fun _ => eq_refl) (fun _ _ => eq_refl)
      (fun _ _ w => redty_elNat w) RedTyEq RedTmEq (fun _ _ h => VTyEq_nat h) v_red).
  Qed.

  Theorem VTyEq_El_cEmpty {l Γ j} :
    [||-v Γ] -> [Γ ||-v<l> tEl (cEmpty j) ≅ tEmpty].
  Proof.
    exact (ValidityIntroDecodingProp.VTyEq_El_code_Empty_prop (El := tEl) (Empty := tEmpty)
      cEmpty (fun _ _ => eq_refl) (fun _ => eq_refl) (fun _ _ => eq_refl)
      (fun _ _ w => redty_elEmpty w) RedTyEq RedTmEq (fun _ _ h => VTyEq_empty h) v_red).
  Qed.

  (** ** Decoding of codes with parts *)

  (** The typing of a code family under a substitution. *)
  Lemma VTmEq_codeFam_ty {l Γ j a b S S' Δ σ σ'} :
    [Γ ||-v<l> a : U j] -> [Γ ,, tEl a ||-v<l> b : U j] ->
    VCtx Γ S -> VCtx (Γ ,, tEl a) S' -> S Δ σ σ' ->
    inhabited ([Δ |- a[σ] : U j] × [Δ ,, tEl a[σ] |- b[up_term_term σ] : U j]).
  Proof.
    exact (ValidityIntroDecodingProp.VTmEq_code_fam_ty_prop (Sort := tSort)
      (FLaws := FormerLaws_term) (El := tEl) (fun _ _ => eq_refl) RedTyEq RedTmEq
      h_level h_refl_l h_tysym h_tmsym h_tmtrans h_conv h_wk h_escty h_esctm h_var0).
  Qed.

  Theorem VTyEq_El_cProd {l Γ j a b} :
    [Γ ||-v<l> a : U j] -> [Γ ,, tEl a ||-v<l> b : U j] ->
    [Γ ||-v<j> tEl (cProd a b) ≅ tProd (tEl a) (tEl b)].
  Proof.
    exact (ValidityIntroDecodingProp.VTyEq_El_code_Prod_prop (Sort := tSort)
      (FLaws := FormerLaws_term) (El := tEl) (Prod := tProd) cProd (fun _ _ => eq_refl)
      (fun _ _ _ => eq_refl) (fun _ _ _ => eq_refl)
      (fun _ _ _ _ tya tyb => redty_elProd tya tyb) RedTyEq RedTmEq
      h_level h_refl_l h_tysym h_tmsym h_tmtrans h_conv h_wk h_escty h_esctm h_var0
      (fun _ _ _ _ _ _ h h' => VTyEq_prod h h') v_El v_red).
  Qed.

  Theorem VTyEq_El_cSig {l Γ j a b} :
    [Γ ||-v<l> a : U j] -> [Γ ,, tEl a ||-v<l> b : U j] ->
    [Γ ||-v<j> tEl (cSig a b) ≅ tSig (tEl a) (tEl b)].
  Proof.
    exact (ValidityIntroDecodingProp.VTyEq_El_code_Sig_prop (Sort := tSort)
      (FLaws := FormerLaws_term) (El := tEl) (Sig := tSig) cSig (fun _ _ => eq_refl)
      (fun _ _ _ => eq_refl) (fun _ _ _ => eq_refl)
      (fun _ _ _ _ tya tyb => redty_elSig tya tyb) RedTyEq RedTmEq
      h_level h_refl_l h_tysym h_tmsym h_tmtrans h_conv h_wk h_escty h_esctm h_var0
      (fun _ _ _ _ _ _ h h' => VTyEq_sig h h') v_El v_red).
  Qed.

  Theorem VTyEq_El_cId {l Γ j a x y} :
    [Γ ||-v<l> a : U j] -> [Γ ||-v<j> x : tEl a] -> [Γ ||-v<j> y : tEl a] ->
    [Γ ||-v<j> tEl (cId a x y) ≅ tId (tEl a) x y].
  Proof.
    exact (ValidityIntroDecodingProp.VTyEq_El_code_Id_prop (Sort := tSort)
      (FLaws := FormerLaws_term) (El := tEl) (Id := tId) cId (fun _ _ => eq_refl)
      (fun _ _ _ _ => eq_refl) (fun _ _ _ _ => eq_refl)
      (fun _ _ _ _ _ tya tyx tyy => redty_elId tya tyx tyy) RedTyEq RedTmEq
      h_level h_refl_l h_esctm
      (fun _ _ _ _ _ _ _ _ hA hx hy => VTyEq_Id hA hx hy) v_El v_red).
  Qed.

End Decoding.
