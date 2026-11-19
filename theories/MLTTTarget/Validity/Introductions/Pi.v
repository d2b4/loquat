(** Validity of D5's Π types: the Π type of a valid domain and a
    codomain valid over it is valid, and so are simple arrows of valid
    types, applications of valid functions to valid arguments, the
    code [cProd] of valid codes, abstractions of valid bodies over
    types valid-convertible to the domain, β-conversion and the
    η-expansion of a valid function.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), files
    theories/Validity/Introductions/Pi.v, Application.v, SimpleArr.v and
    Lambda.v at commit 9ca549d (PiValid, PiValidU, appcongValid,
    simpleArrValid; lamCongValid, lamValid, betaValid, etaValid). D5's validity is not indexed by derivations, so
    the inversions to the domain and codomain (validΠdom, validΠcod)
    are not needed: application takes the codomain's reducibility from
    that of the function's type under the substitutions. The abstractions
    may carry two annotations, each valid-convertible to the domain, as
    D5's congruence rule for abstractions allows. The theorems
    are instances of LibLogRel's ValidityIntroPiProp,
    ValidityIntroLambdaProp and ValidityIntroEtaProp, at D5's
    terms and relation.

    The file is D3's MLTTUniverses.Validity.Introductions.Pi,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Neutral.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Import
  Universe Pi Codes Lambda.
From Loquat.MLTTTarget.LogicalRelation Require Import Reduction.
From Loquat.MLTTTarget.Validity Require Import Validity.
From Loquat.LibLogRel Require ValidityIntroPiProp ValidityIntroLambdaProp ValidityIntroEtaProp.

Section Pi.
  Context `{GenericTypingProperties}.

  (** The relation's laws that the library's lemmas take. *)

  Theorem VTyEq_prod {l Γ F F' G G'} :
    [Γ ||-v<l> F ≅ F'] -> [Γ ,, F ||-v<l> G ≅ G'] ->
    [Γ ||-v<l> tProd F G ≅ tProd F' G'].
  Proof.
    exact (ValidityIntroPiProp.VTyEq_prod_prop (Rel := tRel) (Prod := tProd) (Lam := tLambda)
      (App := tApp) (PLaws := PiLaws_term) RedTyEq RedTmEq
      (fun _ _ _ _ _ _ wfΓ hF hG => RedTyEq_prod wfΓ hF hG)).
  Qed.

  (** Simple arrows. *)
  Theorem VTyEq_arr {l Γ A A' B B'} :
    [Γ ||-v<l> A ≅ A'] -> [Γ ||-v<l> B ≅ B'] -> [Γ ||-v<l> arr A B ≅ arr A' B'].
  Proof.
    exact (ValidityIntroPiProp.VTyEq_arr_prop (Rel := tRel) (Prod := tProd) (Lam := tLambda)
      (App := tApp) (PLaws := PiLaws_term) RedTyEq RedTmEq
      (fun _ _ _ _ _ _ hA hB => RedTyEq_arr hA hB)).
  Qed.

  (** Application. *)
  Theorem VTmEq_app {l Γ F G t t' u u'} :
    [Γ ||-v<l> t ≅ t' : tProd F G] -> [Γ ||-v<l> u ≅ u' : F] ->
    [Γ ||-v<l> tApp t u ≅ tApp t' u' : G[u..]].
  Proof.
    exact (ValidityIntroPiProp.VTmEq_app_prop (Rel := tRel) (Prod := tProd) (Lam := tLambda)
      (App := tApp) (PLaws := PiLaws_term) RedTyEq RedTmEq (fun _ _ _ _ _ _ _ _ hΠ hu => RedTyEq_cod_subst hΠ hu)
      (fun _ _ _ _ _ _ _ _ ht hu => RedTmEq_app ht hu)).
  Qed.

  (** The code of Π types. *)
  Theorem VTmEq_cProd {l Γ j a a' b b'} :
    [Γ ||-v<l> a ≅ a' : U j] -> [Γ ,, tEl a ||-v<l> b ≅ b' : U j] -> j < l ->
    [Γ ||-v<l> cProd a b ≅ cProd a' b' : U j].
  Proof.
    exact (ValidityIntroPiProp.VTmEq_code_prod_prop (Rel := tRel) (Prod := tProd) (Lam := tLambda)
      (App := tApp) (PLaws := PiLaws_term) (Sort := tSort) (FLaws := FormerLaws_term) (El := tEl)
      cProd (fun _ _ _ => eq_refl) RedTyEq RedTmEq
      (fun _ _ _ wfΓ hj => RedTyEq_U wfΓ hj)
      (fun _ _ _ _ _ _ _ wfΓ hj ha hb => RedTmEq_cProd wfΓ hj ha hb)).
  Qed.

End Pi.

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
