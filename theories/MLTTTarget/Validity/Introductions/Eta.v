(** Validity of η for D5: the η-expansion of a valid function is
    valid-equal to it. The theorem is an instance of LibLogRel's
    ValidityIntroEtaProp.v.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Lambda.v at commit 9ca549d
    (etaValid), from the relation's η (LogicalRelation/Introductions/
    Eta.v) under each pair of related substitutions.

    The file is D3's MLTTUniverses.Validity.Introductions.Eta,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Transitivity.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Import Eta.
From Loquat.MLTTTarget.Validity Require Import Validity Properties.
From Loquat.LibLogRel Require ValidityIntroEtaProp.

Section Eta.
  Context `{GenericTypingProperties}.

  Theorem VTmEq_eta {l Γ F G f} :
    [Γ ||-v<l> f : tProd F G] ->
    [Γ ||-v<l> tLambda F (eta_expand f) ≅ f : tProd F G].
  Proof.
    exact (ValidityIntroEtaProp.VTmEq_eta_prop (Rel := tRel) (Prod := tProd) (Lam := tLambda) (App := tApp)
      (PLaws := PiLaws_term) RedTyEq RedTmEq (fun _ _ _ _ _ h => RedTmEq_eta h)
      (fun _ _ _ _ _ _ h h' => RedTmEq_trans h h') (fun _ _ _ _ _ h h' => VCtx_refl_l h h')).
  Qed.

End Eta.
