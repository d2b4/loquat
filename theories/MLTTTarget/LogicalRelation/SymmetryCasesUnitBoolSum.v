(** The cases of the symmetry of D5's logical relation for the unit
    type, booleans and binary sums: the data of each case with its two
    sides swapped, and the term relation of each case flipped,
    transported to the swapped data.

    Source: Written here, in the form of D5's
    MLTTTarget.LogicalRelation.SymmetryCases (after LogRel-Coq at commit
    9ca549d): unit as the empty type, booleans as the natural numbers,
    and sums as identity types, whose summands' relations are flipped
    as the carrier's is.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def, Stdlib.

    License: MIT. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.

Section SymmetryCasesUnitBoolSum.
  Context `{GenericTypingProperties}.

  (** ** The unit type *)

  Definition UnitRedTy_sym {Γ A B} (h : UnitRedTy Γ A B) : UnitRedTy Γ B A :=
    {| UnitRedTy_redL := UnitRedTy_redR _ _ _ h ;
       UnitRedTy_redR := UnitRedTy_redL _ _ _ h |}.

  Lemma UnitRedTmEq_sym {Γ t u} : UnitRedTmEq Γ t u -> UnitRedTmEq Γ u t.
  Proof.
    intros [nfL nfR redt redu ht hu].
    exact (Build_UnitRedTmEq Γ u t nfR nfL redu redt hu ht).
  Qed.

  (** ** Booleans *)

  Definition BoolRedTy_sym {Γ A B} (h : BoolRedTy Γ A B) : BoolRedTy Γ B A :=
    {| BoolRedTy_redL := BoolRedTy_redR _ _ _ h ;
       BoolRedTy_redR := BoolRedTy_redL _ _ _ h |}.

  Lemma BoolRedTmEq_sym {Γ t u} : BoolRedTmEq Γ t u -> BoolRedTmEq Γ u t.
  Proof.
    intros [nfL nfR redt redu htu hp].
    apply Build_BoolRedTmEq with (nfL := nfR) (nfR := nfL);
      [exact redu|exact redt|symmetry; exact htu|].
    destruct hp as [| |n n' hn hn' hnn'];
      [constructor|constructor|constructor 3];
      [exact hn'|exact hn|symmetry; exact hnn'].
  Qed.

  (** ** Binary sums *)

  Definition SumRedTy_sym {Γ A B} (h : SumRedTy Γ A B) : SumRedTy Γ B A :=
    {| SumRedTy_lhsL := SumRedTy_lhsR h ; SumRedTy_lhsR := SumRedTy_lhsL h ;
       SumRedTy_rhsL := SumRedTy_rhsR h ; SumRedTy_rhsR := SumRedTy_rhsL h ;
       SumRedTy_redL := SumRedTy_redR _ _ _ h ;
       SumRedTy_redR := SumRedTy_redL _ _ _ h ;
       SumRedTy_eq := symmetry (SumRedTy_eq _ _ _ h) |}.

  Section Sum.
    Context {Γ A B} (SA : SumRedTy Γ A B) (RL RR : term -> term -> Prop)
      (hlhs : [Γ |- SumRedTy_lhsL SA ≅ SumRedTy_lhsR SA])
      (hrhs : [Γ |- SumRedTy_rhsL SA ≅ SumRedTy_rhsR SA]).

    (** The injections' summands, convertible to the sum's on the left,
        are so to the sum's on the right. *)
    Lemma SumPropEq_sym {t u} :
      SumPropEq SA RL RR u t ->
      SumPropEq (SumRedTy_sym SA) (fun a b => RL b a) (fun a b => RR b a) t u.
    Proof.
      intros [?????? hA' hA'' hB' hB'' hc hc' hd hd' hab
        |?????? hA' hA'' hB' hB'' hc hc' hd hd' hab|n n' hn hn' hnn'].
      all: [> apply inlReq|apply inrReq|apply sumNeReq]; cbn;
        try assumption.
      all: try solve [etransitivity;
        [symmetry; first [exact hlhs|exact hrhs]|eassumption]].
      1,2: eapply ty_conv; [eassumption|apply SumRedTy_eq].
      eapply convneu_conv; [symmetry; exact hnn'|apply SumRedTy_eq].
    Qed.

    Lemma SumRedTmEq_sym {t u} :
      SumRedTmEq SA RL RR u t ->
      SumRedTmEq (SumRedTy_sym SA) (fun a b => RL b a) (fun a b => RR b a) t u.
    Proof.
      intros [nfL nfR redu redt htu hp].
      apply Build_SumRedTmEq with (nfL := nfR) (nfR := nfL); cbn.
      1,2: eapply redtmwf_conv; [eassumption|apply SumRedTy_eq].
      - eapply convtm_conv; [symmetry; exact htu|apply SumRedTy_eq].
      - apply SumPropEq_sym; exact hp.
    Qed.

  End Sum.

End SymmetryCasesUnitBoolSum.
