(** Validity of D5's abstractions: abstractions of valid bodies over
    types valid-convertible to the domain are valid, and so is
    β-conversion.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Lambda.v at commit 9ca549d
    (lamCongValid, lamValid, betaValid). The abstractions here may carry
    two annotations, each valid-convertible to the domain, as D5's
    congruence rule for abstractions allows. The theorems are instances
    of LibLogRel's ValidityIntroLambdaProp, at D5's terms and relation.

    The file is D3's MLTTUniverses.Validity.Introductions.Lambda,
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
  Lambda.
From Loquat.MLTTTarget.Validity Require Import Validity.
From Loquat.MLTTTarget.Validity.Introductions Require Import Pi.
From Loquat.LibLogRel Require ValidityIntroLambdaProp.

Section Lambda.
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

  Theorem VTmEq_lam {l Γ F F' F'' G t u} :
    [Γ ||-v<l> F ≅ F'] -> [Γ ||-v<l> F ≅ F''] -> [Γ ,, F ||-v<l> t ≅ u : G] ->
    [Γ ||-v<l> tLambda F' t ≅ tLambda F'' u : tProd F G].
  Proof.
    exact (ValidityIntroLambdaProp.VTmEq_lam_prop (Rel := tRel) (Prod := tProd) (Lam := tLambda)
      (App := tApp) (PLaws := PiLaws_term) RedTyEq RedTmEq h_level h_refl_l h_tysym h_tmsym
      h_tmtrans h_conv h_tytrans h_wk h_escty
      (fun _ _ _ _ hF hG => VTyEq_prod hF hG)
      (fun _ _ _ _ _ _ _ _ hΠ tyA tyA' cA cA' hb => RedTmEq_lam hΠ tyA tyA' cA cA' hb)).
  Qed.

  (** β-conversion. *)
  Theorem VTmEq_beta {l Γ F G t a} :
    [Γ ,, F ||-v<l> t : G] -> [Γ ||-v<l> a : F] ->
    [Γ ||-v<l> tApp (tLambda F t) a ≅ t[a..] : G[a..]].
  Proof.
    exact (ValidityIntroLambdaProp.VTmEq_beta_prop (Rel := tRel) (Prod := tProd) (Lam := tLambda)
      (App := tApp) (PLaws := PiLaws_term) RedTyEq RedTmEq h_level h_refl_l h_tysym h_tmsym
      h_tmtrans h_conv h_wk h_escty (fun _ _ _ _ _ h => escape_RedTmEq h)
      (fun _ _ _ _ h c t => RedTmEq_var0 h c t)
      (fun _ _ _ _ _ _ _ tyF tyt tya tyu h =>
        RedTmEq_redSubst h (redtm_beta tyF tyt tya) (redtm_refl tyu))).
  Qed.

End Lambda.
