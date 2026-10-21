(** Validity of D5's abstractions: abstractions of valid bodies over
    types valid-convertible to the domain are valid, and so is
    β-conversion.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Lambda.v at commit 9ca549d
    (lamCongValid, lamValid, betaValid). The abstractions here may carry
    two annotations, each valid-convertible to the domain, as D5's
    congruence rule for abstractions allows.

    The file is D3's MLTTUniverses.Validity.Introductions.Lambda,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def,
    MLTTTarget.LogicalRelation.Escape, .Reduction,
    MLTTTarget.LogicalRelation.Introductions.Lambda,
    MLTTTarget.Validity.Validity, .Properties, .Structural,
    .Substitution, MLTTTarget.Validity.Introductions.Pi.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Escape Reduction.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Import
  Lambda.
From Loquat.MLTTTarget.Validity Require Import Validity Properties
  Structural Substitution.
From Loquat.MLTTTarget.Validity.Introductions Require Import Pi.

Section Lambda.
  Context `{GenericTypingProperties}.

  Theorem VTmEq_lam {l Γ F F' F'' G t u} :
    [Γ ||-v<l> F ≅ F'] -> [Γ ||-v<l> F ≅ F''] -> [Γ ,, F ||-v<l> t ≅ u : G] ->
    [Γ ||-v<l> tLambda F' t ≅ tLambda F'' u : tProd F G].
  Proof.
    intros hF' hF'' htu.
    pose proof (VTyEq_prod (VTyEq_refl_l hF') (VTmEq_ty htu)) as hΠ.
    destruct (VTmEq_ctx htu) as [S' h'].
    destruct (VTyEq_ctx hF') as [S h]; exists S; split; [exact h|].
    intros Δ σ σ' hσ; split; [exact (VTyEq_at hΠ h _ _ _ hσ)|].
    pose proof (VTyEq_at hΠ h _ _ _ (VCtx_refl_l h hσ)) as hΠσ.
    destruct (escape_RedTyEq (VTyEq_at hF' h _ _ _ (VCtx_refl_l h hσ)))
      as [[_ tyF' cF']].
    destruct (escape_RedTyEq (VTyEq_at hF'' h _ _ _ hσ)) as [[_ tyF'' cF'']].
    rewrite subst_prod in hΠσ |- *; cbn.
    apply (RedTmEq_lam hΠσ tyF' tyF'' cF' cF'').
    intros Δ' a b ρ wfΔ' hab.
    replace F[σ]⟨ρ⟩ with F[fun n => (σ n)⟨ρ⟩] in hab by (now bsimpl).
    rewrite 3!up_subst_scons_wk.
    exact (proj2 (VTmEq_at htu h' _ _ _ (VCtx_scons h' h (VCtx_wk ρ h wfΔ' hσ) hab))).
  Qed.

  (** β-conversion. *)
  Theorem VTmEq_beta {l Γ F G t a} :
    [Γ ,, F ||-v<l> t : G] -> [Γ ||-v<l> a : F] ->
    [Γ ||-v<l> tApp (tLambda F t) a ≅ t[a..] : G[a..]].
  Proof.
    intros ht ha.
    destruct (VTmEq_ctx ht) as [S' h'].
    destruct (VTmEq_subst1 ht ha) as [S [h hta]]; exists S; split; [exact h|].
    intros Δ σ σ' hσ; destruct (hta _ _ _ hσ) as [hG htaσ]; split; [exact hG|].
    destruct (VCtx_up h' h hσ) as [_ hup].
    destruct (escape_RedTmEq (proj2 (VTmEq_at ht h' _ _ _ (VCtx_refl_l h' hup))))
      as [[tyt _ _]].
    destruct (VTmEq_at ha h _ _ _ (VCtx_refl_l h hσ)) as [hFσ haσ].
    destruct (escape_RedTyEq hFσ) as [[tyF _ _]].
    destruct (escape_RedTmEq haσ) as [[tya _ _]].
    destruct (escape_RedTmEq htaσ) as [[_ tyr _]].
    eapply RedTmEq_redSubst; [exact htaσ| |apply redtm_refl, tyr].
    rewrite 2!singleSubstComm'; cbn.
    exact (redtm_beta tyF tyt tya).
  Qed.

End Lambda.
