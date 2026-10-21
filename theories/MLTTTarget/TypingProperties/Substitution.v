(** Stability of the declarative judgments of D5 under well-typed
    substitutions: typing, type formation and both conversions are
    preserved by a substitution from a well-formed context, the same
    substitution on both sides of a conversion; single substitution
    follows.

    Source: Written here, following D3's
    MLTTUniverses.TypingProperties.Substitution, an induction on the
    derivations that needs no logical relation, with the cases of unit,
    booleans, sums and their codes. The predicates, binder lemmas and
    tactics of its cases are in
    MLTTTarget.TypingProperties.SubstitutionPremises. Functionality in
    convertible substitutions, which D3 proves with its logical
    relation, is not proved here.

    System: MLTTTarget. Layer: syntactic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.DeclarativeTyping, MLTTTarget.DeclarativeInstances,
    MLTTTarget.DeclarativeInduction,
    MLTTTarget.TypingProperties.DeclarativeBoundaries,
    MLTTTarget.TypingProperties.SubstitutionPremises, Stdlib.

    License: MIT. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll DeclarativeTyping
  DeclarativeInstances DeclarativeInduction.
From Loquat.MLTTTarget.TypingProperties Require Import DeclarativeBoundaries
  SubstitutionPremises.

Import DeclarativeTypingData.

Theorem typing_subst : WfDeclInductionConcl (fun _ => True) SbTy SbTm SbTyEq SbTmEq.
Proof.
  apply WfDeclInduction.
  - trivial.
  - trivial.
  - sb @wfTypeU.
  - sb @wfTypeProd.
  - sb @wfTypeNat.
  - sb @wfTypeEmpty.
  - sb @wfTypeSig.
  - sb @wftTypeId.
  - sb @wfTypeUnit.
  - sb @wfTypeBool.
  - sb @wfTypeSum.
  - sb @wfTypeEl.
  - intros * ?? hin Δ σ ? hσ; cbn; now eapply sb_var.
  - sb @wfTermLam.
  - sb @wfTermApp.
  - sb @wfTermZero.
  - sb @wfTermSucc.
  - sb @wfTermNatElim.
  - sb @wfTermEmptyElim.
  - sb @wfTermPair.
  - sb @wfTermFst.
  - sb @wfTermSnd.
  - sb @wfTermRefl.
  - sb @wfTermIdElim.
  - sb @wfTermTt.
  - sb @wfTermTrue.
  - sb @wfTermFalse.
  - sb @wfTermBoolElim.
  - sb @wfTermInl.
  - sb @wfTermInr.
  - sb @wfTermSumElim.
  - sb @wfTermcU.
  - sb @wfTermcNat.
  - sb @wfTermcEmpty.
  - sb @wfTermcProd.
  - sb @wfTermcSig.
  - sb @wfTermcId.
  - sb @wfTermcUnit.
  - sb @wfTermcBool.
  - sb @wfTermcSum.
  - sb @wfTermcLift.
  - sb @wfTermConv.
  - sb @TypePiCong.
  - sb @TypeSigCong.
  - sb @TypeIdCong.
  - sb @TypeSumCong.
  - sb @TypeRefl.
  - sb @TypeElCong.
  - sb @TypeElU.
  - sb @TypeElNat.
  - sb @TypeElEmpty.
  - sb @TypeElProd.
  - sb @TypeElSig.
  - sb @TypeElId.
  - sb @TypeElUnit.
  - sb @TypeElBool.
  - sb @TypeElSum.
  - sb @TypeElLift.
  - sb @TypeSym.
  - sb @TypeTrans.
  - sb @TermBRed.
  - sb @TermAppCong.
  - sb @TermLambdaCong.
  - intros * _ ihf Δ σ ??; cbn.
    assert (e : f⟨↑⟩[up_term_term σ] = f[σ]⟨↑⟩) by now asimpl.
    rewrite e; eapply TermFunEta; now eapply ihf.
  - sb @TermSuccCong.
  - sb @TermNatElimCong.
  - sb @TermNatElimZero.
  - sb @TermNatElimSucc.
  - sb @TermEmptyElimCong.
  - sb @TermPairCong.
  - sb @TermPairEta.
  - sb @TermFstCong.
  - sb @TermFstBeta.
  - sb @TermSndCong.
  - sb @TermSndBeta.
  - sb @TermReflCong.
  - sb @TermIdElim.
  - sb @TermIdElimRefl.
  - sb @TermUnitEta.
  - sb @TermBoolElimCong.
  - sb @TermBoolElimTrue.
  - sb @TermBoolElimFalse.
  - sb @TermInlCong.
  - sb @TermInrCong.
  - sb @TermSumElimCong.
  - sb @TermSumElimInl.
  - sb @TermSumElimInr.
  - sb @TermcProdCong.
  - sb @TermcSigCong.
  - sb @TermcIdCong.
  - sb @TermcSumCong.
  - sb @TermcLiftCong.
  - sb @TermcLiftU.
  - sb @TermcLiftNat.
  - sb @TermcLiftEmpty.
  - sb @TermcLiftProd.
  - sb @TermcLiftSig.
  - sb @TermcLiftId.
  - sb @TermcLiftUnit.
  - sb @TermcLiftBool.
  - sb @TermcLiftSum.
  - sb @TermRefl.
  - sb @TermConv.
  - sb @TermSym.
  - sb @TermTrans.
Qed.

(** Substitution of one term for the last variable. *)
Corollary typing_subst1 Γ T t : [Γ |- t : T] ->
  (forall A, [Γ,, T |- A] -> [Γ |- A[t..]]) ×
  (forall A u, [Γ,, T |- u : A] -> [Γ |- u[t..] : A[t..]]) ×
  (forall A B, [Γ,, T |- A ≅ B] -> [Γ |- A[t..] ≅ B[t..]]) ×
  (forall A u v, [Γ,, T |- u ≅ v : A] -> [Γ |- u[t..] ≅ v[t..] : A[t..]]).
Proof.
  intros Ht.
  assert [|- Γ] by now eapply boundary_tm_ctx.
  assert [Γ |-s t.. : Γ,, T] by now eapply well_subst_single.
  destruct typing_subst as (_ & hty & htm & htyeq & htmeq).
  repeat split; intros.
  - now eapply hty.
  - now eapply htm.
  - now eapply htyeq.
  - now eapply htmeq.
Qed.
