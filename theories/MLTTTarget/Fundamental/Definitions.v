(** The statements of D5's fundamental lemma: a well-formed context is
    valid, and a well-formed type, a typed term and a conversion are
    valid at some level. Also the tactic that raises the levels of
    valid judgments to a common one, and VTmEq_El_level, which brings
    the terms of a decoding to the level of the decoded code.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Fundamental.v at commit 9ca549d (FundCon, FundTy, FundTm,
    FundTyEq, FundTmEq). D3's validity is not indexed by derivations of
    the context and type, so each statement asks only for a level.

    The file is D3's MLTTUniverses.Fundamental.Definitions, unchanged but
    for its imports, which give D5's terms and judgments.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.Validity.Validity, .Structural, .Introductions.Universe,
    Stdlib.

    License: MIT. *)

From Stdlib Require Import Lia.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.Validity Require Import Validity Structural.
From Loquat.MLTTTarget.Validity.Introductions Require Import Universe.

Section Definitions.
  Context `{GenericTypingProperties}.

  Definition FundCon (Γ : context) : Prop := [||-v Γ].

  Definition FundTy (Γ : context) (A : term) : Prop :=
    exists l, [Γ ||-v<l> A].

  Definition FundTyEq (Γ : context) (A B : term) : Prop :=
    exists l, [Γ ||-v<l> A ≅ B].

  Definition FundTm (Γ : context) (A t : term) : Prop :=
    exists l, [Γ ||-v<l> t : A].

  Definition FundTmEq (Γ : context) (A t u : term) : Prop :=
    exists l, [Γ ||-v<l> t ≅ u : A].

  (** Terms of the decoding of a code of [U j] are valid at level [j]. *)
  Lemma VTmEq_El_level {l l' Γ j a a' x x'} :
    [Γ ||-v<l> a ≅ a' : U j] -> [Γ ||-v<l'> x ≅ x' : tEl a] ->
    [Γ ||-v<j> x ≅ x' : tEl a].
  Proof.
    intros ha hx; exact (VTmEq_conv (VTyEq_refl_l (VTyEq_El ha)) hx).
  Qed.
End Definitions.

(** Close a valid judgment at a level by one in context at a level
    below it. *)
Ltac fund_up :=
  first
  [ eapply VTyEq_cumu; [|eassumption]; lia
  | eapply VTmEq_cumu; [|eassumption]; lia ].

(** Open the hypotheses of a case of the fundamental lemma. *)
Ltac fund_intros :=
  intros;
  repeat match goal with
  | h : FundTy _ _ |- _ => destruct h
  | h : FundTyEq _ _ _ |- _ => destruct h
  | h : FundTm _ _ _ |- _ => destruct h
  | h : FundTmEq _ _ _ _ |- _ => destruct h
  end.
