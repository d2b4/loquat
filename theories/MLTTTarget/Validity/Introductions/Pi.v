(** Validity of D5's Π types: the Π type of a valid domain and a
    codomain valid over it is valid, and so are simple arrows of valid
    types, applications of valid functions to valid arguments, and the
    code [cProd] of valid codes.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), files
    theories/Validity/Introductions/Pi.v, Application.v and SimpleArr.v
    at commit 9ca549d (PiValid, PiValidU, appcongValid,
    simpleArrValid). D5's validity is not indexed by derivations, so
    the inversions to the domain and codomain (validΠdom, validΠcod)
    are not needed: application takes the codomain's reducibility from
    that of the function's type under the substitutions. The theorems,
    and the substitution lemma [up_subst_scons_wk] that the files of
    abstractions and Σ types read, are instances of LibLogRel's
    ValidityIntroPiProp, at D5's terms and relation.

    The file is D3's MLTTUniverses.Validity.Introductions.Pi,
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
  Universe Pi Codes.
From Loquat.MLTTTarget.Validity Require Import Validity.
From Loquat.LibLogRel Require ValidityIntroPiProp.

Section Pi.
  Context `{GenericTypingProperties}.

  (** The relation's laws that the library's lemmas take. *)
  Local Notation h_level := (fun _ _ _ _ _ _ h h' => RedTmEq_level h h').
  Local Notation h_refl_l := (fun _ _ _ _ h => RedTyEq_refl_l h).
  Local Notation h_tysym := (fun _ _ _ _ h => RedTyEq_sym h).
  Local Notation h_tmsym := (fun _ _ _ _ _ h => RedTmEq_sym h).
  Local Notation h_tmtrans := (fun _ _ _ _ _ _ h h' => RedTmEq_trans h h').
  Local Notation h_conv := (fun _ _ _ _ _ _ _ h h' => RedTmEq_conv h h').
  Local Notation h_wk := (fun _ _ _ _ _ _ ρ w h => RedTmEq_wk ρ w h).

  (** The codomain of a Π type under a weakened substitution. *)
  Lemma up_subst_scons_wk {Δ Δ'} (ρ : Δ' ≤ Δ) t a σ :
    t[up_term_term σ][a .: (ρ >> tRel)] = t[a .: fun n => (σ n)⟨ρ⟩].
  Proof. exact (ValidityIntroPiProp.up_subst_scons_wk_prop (Rel := tRel) ρ t a σ). Qed.

  Theorem VTyEq_prod {l Γ F F' G G'} :
    [Γ ||-v<l> F ≅ F'] -> [Γ ,, F ||-v<l> G ≅ G'] ->
    [Γ ||-v<l> tProd F G ≅ tProd F' G'].
  Proof.
    exact (ValidityIntroPiProp.VTyEq_prod_prop (Rel := tRel) (Prod := tProd) (Lam := tLambda)
      (App := tApp) (PLaws := PiLaws_term) RedTyEq RedTmEq h_level h_refl_l h_wk
      (fun _ _ _ _ _ _ wfΓ hF hG => RedTyEq_prod wfΓ hF hG)).
  Qed.

  (** Simple arrows. *)
  Theorem VTyEq_arr {l Γ A A' B B'} :
    [Γ ||-v<l> A ≅ A'] -> [Γ ||-v<l> B ≅ B'] -> [Γ ||-v<l> arr A B ≅ arr A' B'].
  Proof.
    exact (ValidityIntroPiProp.VTyEq_arr_prop (Rel := tRel) (Prod := tProd) (Lam := tLambda)
      (App := tApp) (PLaws := PiLaws_term) RedTyEq RedTmEq h_level h_refl_l
      (fun _ _ _ _ _ _ hA hB => RedTyEq_arr hA hB)).
  Qed.

  (** Application. *)
  Theorem VTmEq_app {l Γ F G t t' u u'} :
    [Γ ||-v<l> t ≅ t' : tProd F G] -> [Γ ||-v<l> u ≅ u' : F] ->
    [Γ ||-v<l> tApp t u ≅ tApp t' u' : G[u..]].
  Proof.
    exact (ValidityIntroPiProp.VTmEq_app_prop (Rel := tRel) (Prod := tProd) (Lam := tLambda)
      (App := tApp) (PLaws := PiLaws_term) RedTyEq RedTmEq h_level h_refl_l h_tysym h_tmsym
      h_tmtrans h_conv (fun _ _ _ _ _ _ _ _ hΠ hu => RedTyEq_cod_subst hΠ hu)
      (fun _ _ _ _ _ _ _ _ ht hu => RedTmEq_app ht hu)).
  Qed.

  (** The code of Π types. *)
  Theorem VTmEq_cProd {l Γ j a a' b b'} :
    [Γ ||-v<l> a ≅ a' : U j] -> [Γ ,, tEl a ||-v<l> b ≅ b' : U j] -> j < l ->
    [Γ ||-v<l> cProd a b ≅ cProd a' b' : U j].
  Proof.
    exact (ValidityIntroPiProp.VTmEq_code_prod_prop (Rel := tRel) (Prod := tProd) (Lam := tLambda)
      (App := tApp) (PLaws := PiLaws_term) (Sort := tSort) (FLaws := FormerLaws_term) (El := tEl)
      cProd (fun _ _ => eq_refl) (fun _ _ _ => eq_refl) RedTyEq RedTmEq h_level h_refl_l h_wk
      (fun _ _ _ wfΓ hj => RedTyEq_U wfΓ hj)
      (fun _ _ _ _ _ _ _ wfΓ hj ha hb => RedTmEq_cProd wfΓ hj ha hb)).
  Qed.

End Pi.
