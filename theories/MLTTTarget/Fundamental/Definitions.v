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
    The statements are LibLogRel.FundamentalDefProp's at this
    system's relation, which LibLogRel's cases over the Prop-valued
    relations conclude.

    The file is D3's MLTTUniverses.Fundamental.Definitions, with D5's
    imports, which give D5's terms and judgments, and the tactic, which
    D5's cases for unit, booleans and sums use and D3 no longer does.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import Lia.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.Validity Require Import Validity Structural.
From Loquat.MLTTTarget.Validity.Introductions Require Import Universe.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.LibLogRel Require FundamentalDefProp.

Section Definitions.
  Context `{GenericTypingProperties}.

  (** The judgments of the fundamental lemma: LibLogRel's at this
      system's relation. *)
  Definition FundCon (Γ : context) : Prop :=
    FundamentalDefProp.FundConProp RedTyEq RedTmEq Γ.

  Definition FundTy (Γ : context) (A : term) : Prop :=
    FundamentalDefProp.FundTyProp RedTyEq RedTmEq Γ A.

  Definition FundTyEq (Γ : context) (A B : term) : Prop :=
    FundamentalDefProp.FundTyEqProp RedTyEq RedTmEq Γ A B.

  Definition FundTm (Γ : context) (A t : term) : Prop :=
    FundamentalDefProp.FundTmProp RedTyEq RedTmEq Γ A t.

  Definition FundTmEq (Γ : context) (A t u : term) : Prop :=
    FundamentalDefProp.FundTmEqProp RedTyEq RedTmEq Γ A t u.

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
