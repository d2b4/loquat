(** Validity of D5's universes: in a valid context, the universe [U j]
    is a valid type at every level above [j]; the decodings of valid
    codes are valid types at the level of their universe; the lift of
    valid codes is valid, and its decoding valid-convertible to that of
    the code. The theorems are instances of LibLogRel's
    ValidityIntroUniverseProp.v.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Universe.v at commit 9ca549d, its
    UValid and univValid, for each universe of D5's hierarchy; the
    lifts are written here.

    The file is D3's MLTTUniverses.Validity.Introductions.Universe,
    unchanged but for its imports, which give D5's terms and
    judgments.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.MLTTTarget.LogicalRelation.Introductions Require Import
  Universe Lift.
From Loquat.MLTTTarget.Validity Require Import Validity.
From Loquat.LibLogRel Require ValidityIntroUniverseProp.

Section Universe.
  Context `{GenericTypingProperties}.

  Theorem VTyEq_U {l Γ j} : [||-v Γ] -> j < l -> [Γ ||-v<l> U j].
  Proof.
    exact (ValidityIntroUniverseProp.VTyEq_U_prop (Sort := tSort)
      (FLaws := FormerLaws_term) RedTyEq RedTmEq
      (fun _ _ _ wfΓ hj => RedTyEq_U wfΓ hj)).
  Qed.

  (** The decodings of valid codes. *)
  Theorem VTyEq_El {l Γ j a a'} :
    [Γ ||-v<l> a ≅ a' : U j] -> [Γ ||-v<j> tEl a ≅ tEl a'].
  Proof.
    exact (ValidityIntroUniverseProp.VTyEq_El_prop (Sort := tSort)
      (El := tEl) (Lift := cLift) (FLaws := FormerLaws_term)
      (LLaws := LiftLaws_term) RedTyEq RedTmEq
      (fun _ _ _ _ _ h => RedTmEq_U_El h)).
  Qed.

  (** Lifts. *)
  Theorem VTmEq_cLift {l l' Γ j a a'} :
    S j < l' -> [Γ ||-v<l> a ≅ a' : U j] ->
    [Γ ||-v<l'> cLift a ≅ cLift a' : U (S j)].
  Proof.
    exact (ValidityIntroUniverseProp.VTmEq_Lift_prop (Sort := tSort)
      (El := tEl) (Lift := cLift) (FLaws := FormerLaws_term)
      (LLaws := LiftLaws_term) RedTyEq RedTmEq
      (fun _ _ _ wfΓ hj => RedTyEq_U wfΓ hj)
      (fun _ _ _ _ _ _ hj h => RedTmEq_cLift hj h)).
  Qed.

  Theorem VTyEq_El_lift {l Γ j a a'} :
    [Γ ||-v<l> a ≅ a' : U j] -> [Γ ||-v<j> tEl (cLift a) ≅ tEl a'].
  Proof.
    exact (ValidityIntroUniverseProp.VTyEq_El_lift_prop (Sort := tSort)
      (El := tEl) (Lift := cLift) (FLaws := FormerLaws_term)
      (LLaws := LiftLaws_term) RedTyEq RedTmEq
      (fun _ _ _ _ _ h => RedTyEq_El_lift h)).
  Qed.

End Universe.
