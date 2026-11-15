(** Substitution in D5's validity: substitutions related by a valid
    context extend by reducibly equal heads and lift under a binder,
    and substituting valid terms into valid types and terms gives valid
    types and terms. All are instances of LibLogRel's
    ValiditySubstitutionProp.v.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Properties.v at commit 9ca549d (consSubst,
    liftSubst', substS, substSTm), for D5's validity.

    The file is D3's MLTTUniverses.Validity.Substitution,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape
  Irrelevance Conversion Neutral Symmetry Transitivity Weakening.
From Loquat.MLTTTarget.Validity Require Import Validity.
From Loquat.LibLogRel Require ValiditySubstitutionProp.

Section Substitution.
  Context `{GenericTypingProperties}.

  (** The relation's laws that the library's lemmas take. *)
  Local Notation h_level := (fun _ _ _ _ _ _ h h' => RedTmEq_level h h').
  Local Notation h_refl_l := (fun _ _ _ _ h => RedTyEq_refl_l h).
  Local Notation h_tysym := (fun _ _ _ _ h => RedTyEq_sym h).
  Local Notation h_tmsym := (fun _ _ _ _ _ h => RedTmEq_sym h).
  Local Notation h_tmtrans := (fun _ _ _ _ _ _ h h' => RedTmEq_trans h h').
  Local Notation h_conv := (fun _ _ _ _ _ _ _ h h' => RedTmEq_conv h h').

  (** ** Extending and lifting related substitutions *)

  (** Related substitutions extended by reducibly equal heads, at any
      level, are related by the extended context. *)
  Lemma VCtx_scons {Γ A S S' Δ σ σ' l t t'} :
    VCtx (Γ ,, A) S' -> VCtx Γ S -> S Δ σ σ' ->
    [Δ ||-<l> t ≅ t' : A[σ]] -> S' Δ (t .: σ) (t' .: σ').
  Proof. exact (ValiditySubstitutionProp.VCtx_scons_prop RedTyEq RedTmEq h_level h_refl_l). Qed.

  (** Related substitutions lift under a binder of the context. *)
  Lemma VCtx_up {Γ A S S' Δ σ σ'} :
    VCtx (Γ ,, A) S' -> VCtx Γ S -> S Δ σ σ' ->
    inhabited ([|- Δ ,, A[σ]]) /\
    S' (Δ ,, A[σ]) (up_term_term σ) (up_term_term σ').
  Proof.
    exact (ValiditySubstitutionProp.VCtx_up_prop RedTyEq RedTmEq h_level h_refl_l h_tysym h_tmsym h_tmtrans
      h_conv (fun _ _ _ _ _ _ ρ w h => RedTmEq_wk ρ w h) (fun _ _ _ _ h => escape_RedTyEq h)
      (fun _ _ _ _ h c t => RedTmEq_var0 h c t)).
  Qed.

  (** ** Substituting valid terms *)

  Theorem VTyEq_subst1 {l l' Γ A P Q n n'} :
    [Γ ,, A ||-v<l> P ≅ Q] -> [Γ ||-v<l'> n ≅ n' : A] ->
    [Γ ||-v<l> P[n..] ≅ Q[n'..]].
  Proof. exact (ValiditySubstitutionProp.VTyEq_subst1_prop RedTyEq RedTmEq h_level h_refl_l). Qed.

  Theorem VTmEq_subst1 {l l' Γ A P t u n n'} :
    [Γ ,, A ||-v<l> t ≅ u : P] -> [Γ ||-v<l'> n ≅ n' : A] ->
    [Γ ||-v<l> t[n..] ≅ u[n'..] : P[n..]].
  Proof.
    exact (ValiditySubstitutionProp.VTmEq_subst1_prop RedTyEq RedTmEq h_level h_refl_l h_tysym h_tmsym
      h_tmtrans h_conv).
  Qed.

End Substitution.
