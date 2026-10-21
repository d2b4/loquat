(** Validity of η for D5: the η-expansion of a valid function is
    valid-equal to it.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Lambda.v at commit 9ca549d
    (etaValid), from the relation's η (LogicalRelation/Introductions/
    Eta.v) under each pair of related substitutions.

    The file is D3's MLTTUniverses.Validity.Introductions.Eta,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def,
    MLTTTarget.LogicalRelation.Transitivity,
    MLTTTarget.LogicalRelation.Introductions.Eta,
    MLTTTarget.Validity.Validity, .Properties.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Transitivity.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Import Eta.
From Loquat.MLTTTarget.Validity Require Import Validity Properties.

Section Eta.
  Context `{GenericTypingProperties}.

  Theorem VTmEq_eta {l Γ F G f} :
    [Γ ||-v<l> f : tProd F G] ->
    [Γ ||-v<l> tLambda F (eta_expand f) ≅ f : tProd F G].
  Proof.
    intros [S [h hf]]; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    destruct (hf _ _ _ hσ) as [hΠ hfσ]; split; [exact hΠ|].
    destruct (hf _ _ _ (VCtx_refl_l h hσ)) as [_ hfσσ].
    rewrite subst_prod in hfσ, hfσσ |- *.
    replace ((tLambda F (eta_expand f))[σ])
      with (tLambda F[σ] (tApp f[σ]⟨↑⟩ (tRel 0)))
      by (cbn; now rewrite shift_up_eq).
    exact (RedTmEq_trans (RedTmEq_eta hfσσ) hfσ).
  Qed.

End Eta.
