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
    that of the function's type under the substitutions.

    The file is D3's MLTTUniverses.Validity.Introductions.Pi,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def,
    MLTTTarget.LogicalRelation.Escape,
    MLTTTarget.LogicalRelation.Introductions.Universe, .Pi, .Codes,
    MLTTTarget.Validity.Validity, .Properties, .Structural,
    .Substitution.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Import
  Universe Pi Codes.
From Loquat.MLTTTarget.Validity Require Import Validity Properties
  Structural Substitution.

Section Pi.
  Context `{GenericTypingProperties}.

  (** The codomain of a Π type under a weakened substitution. *)
  Lemma up_subst_scons_wk {Δ Δ'} (ρ : Δ' ≤ Δ) t a σ :
    t[up_term_term σ][a .: (ρ >> tRel)] = t[a .: fun n => (σ n)⟨ρ⟩].
  Proof.
    bsimpl; apply ext_term; intros [|n]; cbn; [reflexivity|].
    now rewrite rinstInst'_term.
  Qed.

  Theorem VTyEq_prod {l Γ F F' G G'} :
    [Γ ||-v<l> F ≅ F'] -> [Γ ,, F ||-v<l> G ≅ G'] ->
    [Γ ||-v<l> tProd F G ≅ tProd F' G'].
  Proof.
    intros [S [h hF]] [S' [h' hG]]; exists S; split; [exact h|].
    intros Δ σ σ' hσ; destruct (VCtx_wf h hσ) as [wfΔ].
    rewrite 2!subst_prod; apply (RedTyEq_prod wfΔ).
    - intros Δ' ρ wfΔ'.
      pose proof (hF _ _ _ (VCtx_wk ρ h wfΔ' hσ)); now bsimpl.
    - intros Δ' a b ρ wfΔ' hab.
      replace F[σ]⟨ρ⟩ with F[fun n => (σ n)⟨ρ⟩] in hab by (now bsimpl).
      rewrite 2!up_subst_scons_wk.
      exact (hG _ _ _ (VCtx_scons h' h (VCtx_wk ρ h wfΔ' hσ) hab)).
  Qed.

  (** Simple arrows. *)
  Theorem VTyEq_arr {l Γ A A' B B'} :
    [Γ ||-v<l> A ≅ A'] -> [Γ ||-v<l> B ≅ B'] -> [Γ ||-v<l> arr A B ≅ arr A' B'].
  Proof.
    intros [S [h hA]] hB; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    rewrite 2!subst_arr.
    exact (RedTyEq_arr (hA _ _ _ hσ) (VTyEq_at hB h _ _ _ hσ)).
  Qed.

  (** Application. *)
  Theorem VTmEq_app {l Γ F G t t' u u'} :
    [Γ ||-v<l> t ≅ t' : tProd F G] -> [Γ ||-v<l> u ≅ u' : F] ->
    [Γ ||-v<l> tApp t u ≅ tApp t' u' : G[u..]].
  Proof.
    intros htt' huu'.
    pose proof (VTmEq_trans huu' (VTmEq_sym huu')) as huu.
    destruct htt' as [S [h htt']]; exists S; split; [exact h|].
    intros Δ σ σ' hσ; destruct (htt' _ _ _ hσ) as [hΠ htσ].
    destruct (VTmEq_at huu' h _ _ _ hσ) as [_ huσ].
    destruct (VTmEq_at huu h _ _ _ hσ) as [_ huuσ].
    rewrite subst_prod in hΠ, htσ; rewrite 2!singleSubstComm'.
    exact (conj (RedTyEq_cod_subst hΠ huuσ) (RedTmEq_app htσ huσ)).
  Qed.

  (** The code of Π types. *)
  Theorem VTmEq_cProd {l Γ j a a' b b'} :
    [Γ ||-v<l> a ≅ a' : U j] -> [Γ ,, tEl a ||-v<l> b ≅ b' : U j] -> j < l ->
    [Γ ||-v<l> cProd a b ≅ cProd a' b' : U j].
  Proof.
    intros [S [h ha]] [S' [h' hb]] hj; exists S; split; [exact h|].
    intros Δ σ σ' hσ; destruct (VCtx_wf h hσ) as [wfΔ]; cbn.
    split; [exact (RedTyEq_U wfΔ hj)|apply (RedTmEq_cProd wfΔ hj)].
    - intros Δ' ρ wfΔ'.
      destruct (ha _ _ _ (VCtx_wk ρ h wfΔ' hσ)) as [_ haρ]; revert haρ.
      now bsimpl.
    - intros Δ' t u ρ wfΔ' htu.
      replace (tEl a[σ])⟨ρ⟩ with (tEl a)[fun n => (σ n)⟨ρ⟩] in htu
        by (now bsimpl).
      rewrite 2!up_subst_scons_wk.
      exact (proj2 (hb _ _ _ (VCtx_scons h' h (VCtx_wk ρ h wfΔ' hσ) htu))).
  Qed.

End Pi.
