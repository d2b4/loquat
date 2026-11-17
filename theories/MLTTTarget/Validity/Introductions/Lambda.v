(** Validity of D5's abstractions: abstractions of valid bodies over
    types valid-convertible to the domain are valid, and so are
    β-conversion and the η-expansion of a valid function.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Lambda.v at commit 9ca549d
    (lamCongValid, lamValid, betaValid, etaValid). The abstractions here may carry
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
From Loquat.MLTTTarget.LogicalRelation Require Import Reduction Irrelevance Neutral Transitivity.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Import
  Lambda Eta.
From Loquat.MLTTTarget.Validity Require Import Validity.
From Loquat.MLTTTarget.Validity.Introductions Require Import Pi.
From Loquat.LibLogRel Require ValidityIntroLambdaProp ValidityIntroEtaProp.

Section Lambda.
  Context `{GenericTypingProperties}.

  (** The relation's laws that the library's lemmas take. *)

  Theorem VTmEq_lam {l Γ F F' F'' G t u} :
    [Γ ||-v<l> F ≅ F'] -> [Γ ||-v<l> F ≅ F''] -> [Γ ,, F ||-v<l> t ≅ u : G] ->
    [Γ ||-v<l> tLambda F' t ≅ tLambda F'' u : tProd F G].
  Proof.
    exact (ValidityIntroLambdaProp.VTmEq_lam_prop (Rel := tRel) (Prod := tProd) (Lam := tLambda)
      (App := tApp) (PLaws := PiLaws_term) RedTyEq RedTmEq
      (fun _ _ _ _ hF hG => VTyEq_prod hF hG)
      (fun _ _ _ _ _ _ _ _ hΠ tyA tyA' cA cA' hb => RedTmEq_lam hΠ tyA tyA' cA cA' hb)).
  Qed.

  (** β-conversion. *)
  Theorem VTmEq_beta {l Γ F G t a} :
    [Γ ,, F ||-v<l> t : G] -> [Γ ||-v<l> a : F] ->
    [Γ ||-v<l> tApp (tLambda F t) a ≅ t[a..] : G[a..]].
  Proof.
    exact (ValidityIntroLambdaProp.VTmEq_beta_prop (Rel := tRel) (Prod := tProd) (Lam := tLambda)
      (App := tApp) (PLaws := PiLaws_term) RedTyEq RedTmEq
      (fun _ _ _ _ _ _ _ tyF tyt tya tyu h =>
        RedTmEq_redSubst h (redtm_beta tyF tyt tya) (redtm_refl tyu))).
  Qed.

  (** η: the η-expansion of a valid function is valid-equal to it, from
      the relation's η under each pair of related substitutions. *)
  Theorem VTmEq_eta {l Γ F G f} :
    [Γ ||-v<l> f : tProd F G] ->
    [Γ ||-v<l> tLambda F (eta_expand f) ≅ f : tProd F G].
  Proof.
    exact (ValidityIntroEtaProp.VTmEq_eta_prop (Rel := tRel) (Prod := tProd) (Lam := tLambda) (App := tApp)
      (PLaws := PiLaws_term) RedTyEq RedTmEq (fun _ _ _ _ _ h => RedTmEq_eta h)).
  Qed.

End Lambda.
