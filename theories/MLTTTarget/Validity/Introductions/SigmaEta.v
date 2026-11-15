(** Validity of η for D5's Σ types: the η-expansion of a valid term of
    a Σ type is valid-equal to it. The theorem is an instance of
    LibLogRel's ValidityIntroSigmaEtaProp.v.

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

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation Require Import Transitivity Conversion.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Import
  SigmaEta.
From Loquat.MLTTTarget.Validity Require Import Validity.
From Loquat.LibLogRel Require ValidityIntroSigmaEtaProp.

Section SigmaEta.
  Context `{GenericTypingProperties}.

  Theorem VTmEq_pair_eta {l Γ F G p} :
    [Γ ||-v<l> p : tSig F G] ->
    [Γ ||-v<l> tPair F G (tFst p) (tSnd p) ≅ p : tSig F G].
  Proof.
    exact (ValidityIntroSigmaEtaProp.VTmEq_pair_eta_prop (Rel := tRel) (Sig := tSig) (Pair := tPair) (Fst := tFst)
      (Snd := tSnd) (Id := tId) (Refl := tRefl) (IdElim := tIdElim) (SILaws := SigIdLaws_term) RedTyEq RedTmEq
      (fun _ _ _ _ _ h => RedTmEq_pair_eta h) (fun _ _ _ _ _ _ h h' => RedTmEq_trans h h')
      (fun _ _ _ _ _ h => RedTmEq_refl_l h)).
  Qed.

End SigmaEta.
