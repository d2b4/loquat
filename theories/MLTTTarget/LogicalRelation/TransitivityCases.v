(** The cases of the transitivity of D5's logical relation for
    universes, whose codes are D5's, and the closure of the relation
    under equivalence of term relations. The cases of neutral types,
    natural numbers, the empty type and identity types are LibLogRel's
    LogRelTransitivityCasesProp.v, which this file re-exports.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Transitivity.v at commit 9ca549d, its
    transLRU, with the term relations of the lower levels composed by
    a hypothesis.
    The file is D3's MLTTUniverses.LogicalRelation.TransitivityCases,
    with the cases of unit, booleans and sums in LR_rel_equiv and its
    imports giving D5's terms and judgments; the other new cases are in
    MLTTTarget.LogicalRelation.TransitivityCasesUnitBoolSum.

    System: MLTTTarget. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.
From Loquat.LibLogRel Require Export LogRelTransitivityCasesProp.

Section TransitivityCases.
  Context `{GenericTypingProperties}.

  (** Each case accepts any equivalent term relation. *)
  Lemma LR_rel_equiv {l rec Γ A B R R'} :
    LR l rec Γ A B R -> RelEquiv R R' -> LR l rec Γ A B R'.
  Proof.
    intros h hR; destruct h as [Γ A B R h|Γ A B R|Γ A B R|Γ A B R|Γ A B R
      |Γ A B R|Γ A B R|Γ A B R|Γ A B R|Γ A B R];
      [eapply (LRU h)|eapply LRne|eapply LRPi|eapply LRSig
      |eapply LRNat|eapply LREmpty|eapply LRId
      |eapply LRUnit|eapply LRBool|eapply LRSum]; try eassumption.
    all: eapply RelEquiv_trans; [apply RelEquiv_sym; exact hR|eassumption].
  Qed.

  (** ** Universes *)

  Lemma UCodeEq_trans {j Γ t u v} :
    UCodeEq j Γ t u -> UCodeEq j Γ u v -> UCodeEq j Γ t v.
  Proof.
    intros [rt ru htu] [ru' rv huv].
    assert (e : URedTm_te _ _ _ ru = URedTm_te _ _ _ ru').
    { eapply redtmwf_det; [apply isCode_whnf, URedTm_code
        |apply isCode_whnf, URedTm_code|apply URedTm_red|apply URedTm_red]. }
    apply Build_UCodeEq with (redL := rt) (redR := rv).
    etransitivity; [exact htu|rewrite e; exact huv].
  Qed.

  Lemma URedTmEq_trans {rec : RedRel} {j Γ t u v} :
    (forall A B C R R', rec Γ A B R -> rec Γ B C R' -> exists R'', rec Γ A C R'') ->
    URedTmEq rec j Γ t u -> URedTmEq rec j Γ u v -> URedTmEq rec j Γ t v.
  Proof.
    intros hrec [ctu rtu] [cuv ruv]; constructor.
    - intros n; exact (UCodeEq_trans (ctu n) (cuv n)).
    - intros n m; destruct (rtu n 0) as [R1 h1], (ruv 0 m) as [R2 h2].
      exact (hrec _ _ _ _ _ h1 h2).
  Qed.

End TransitivityCases.
