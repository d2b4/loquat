(** Validity of η for D5's Σ types: the η-expansion of a valid term of
    a Σ type is valid-equal to it.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Sigma.v at commit 9ca549d
    (sigEtaValid). The relation's η for pairs ([RedTmEq_pair_eta])
    needs only the Σ type's reducibility, so no validity of its parts
    is assumed.

    The file is D3's MLTTUniverses.Validity.Introductions.SigmaEta,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def,
    MLTTTarget.LogicalRelation.Symmetry, .Transitivity, .Conversion,
    MLTTTarget.LogicalRelation.Introductions.SigmaEta,
    MLTTTarget.Validity.Validity.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Symmetry
  Transitivity Conversion.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Import
  SigmaEta.
From Loquat.MLTTTarget.Validity Require Import Validity.

Section SigmaEta.
  Context `{GenericTypingProperties}.

  Theorem VTmEq_pair_eta {l Γ F G p} :
    [Γ ||-v<l> p : tSig F G] ->
    [Γ ||-v<l> tPair F G (tFst p) (tSnd p) ≅ p : tSig F G].
  Proof.
    intros [S [h hp]]; exists S; split; [exact h|]; intros Δ σ σ' hσ.
    destruct (hp _ _ _ hσ) as [hΣ hpσ]; split; [exact hΣ|].
    rewrite subst_sig in hpσ |- *; cbn.
    exact (RedTmEq_trans (RedTmEq_pair_eta (RedTmEq_refl_l hpσ)) hpσ).
  Qed.

End SigmaEta.
