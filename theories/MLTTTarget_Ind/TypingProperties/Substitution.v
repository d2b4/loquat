(** Stability of the declarative judgments of D5-Ind under well-typed
    substitutions, the signature's declarations scoped: typing, type
    formation, both conversions and the telescope judgments are
    preserved by a substitution from a well-formed context, the same
    substitution on both sides of a conversion; single substitution
    follows. D5's (MLTTTarget/TypingProperties/Substitution.v), with
    the cases of the families and the telescopes, which are
    MLTTTarget_Ind.TypingProperties.SubstitutionCasesFamily's.

    Source: Adapted from D5's Substitution.v, written there following
    D3's MLTTUniverses.TypingProperties.Substitution, an induction on
    the derivations that needs no logical relation. The predicates,
    binder lemmas and tactics of its cases are in
    MLTTTarget_Ind.TypingProperties.SubstitutionPremises. Functionality
    in convertible substitutions is not proved here.

    System: MLTTTarget_Ind. Layer: syntactic metatheory.

    License: MIT. *)

From Loquat.MLTTTarget_Ind.Syntax Require Import All.
From Loquat.MLTTTarget_Ind Require Import GenericAll DeclarativeTyping
  DeclarativeInstances DeclarativeInduction.
From Loquat.MLTTTarget_Ind.TypingProperties Require Import WeakeningCasesFamily
  DeclarativeBoundaries WeakDeclarativeInstance SubstitutionPremises
  SubstitutionCasesFamily.
From Loquat.LibLogRel Require SubstBasics.

Import DeclarativeTypingData WeakDeclarativeTypingProperties.

Section TypingSubst.
  Context {Σ : Signature} {HΣ : SignatureScoped}.

Theorem typing_subst :
  WfDeclInductionConcl (fun _ => True) SbTy SbTm SbTyEq SbTmEq sb_tele sb_tele_conv.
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
  - intros * HD _ _ _ ihps _ ihixs.
    exact (sb_ty_ind _ _ _ _ _ HD ihps ihixs).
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
  - intros * HD Hc _ _ _ ihps _ ihxs.
    exact (sb_tm_con _ _ _ _ _ _ _ HD Hc ihps ihxs).
  - intros * HD _ ihps _ ihP Hbs _ ihbs _ ihixs _ iht.
    exact (sb_tm_elim _ _ _ _ _ _ _ _ _ HD ihps ihP Hbs ihbs ihixs iht).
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
  - intros * HD _ _ _ ihps _ ihixs.
    exact (sb_tyeq_ind _ _ _ _ _ _ _ HD ihps ihixs).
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
  - intros * HD Hc _ _ _ ihps _ ihxs.
    exact (sb_tmeq_con _ _ _ _ _ _ _ _ _ HD Hc ihps ihxs).
  - intros * HD _ ihps _ ihP Hbs Hbs' _ ihbs _ ihixs _ iht.
    exact (sb_tmeq_elim _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD ihps ihP Hbs Hbs' ihbs
      ihixs iht).
  - intros * HD Hc _ ihps _ ihP Hbs _ ihbs _ ihxs.
    exact (sb_tmeq_iota _ _ _ _ _ _ _ _ _ _ HD Hc ihps ihP Hbs ihbs ihxs).
  - intros; apply sb_tele_nil.
  - intros * _ iht _ ihts.
    exact (sb_tele_cons _ _ _ _ _ _ iht ihts).
  - intros; apply sb_tele_conv_nil.
  - intros * _ iht _ ihts.
    exact (sb_tele_conv_cons _ _ _ _ _ _ _ _ iht ihts).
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
  assert [Γ |-s t.. : Γ,, T] by now eapply (SubstBasics.well_subst_single (term := term) (ta := de)).
  destruct typing_subst as (_ & hty & htm & htyeq & htmeq & _).
  repeat split; intros.
  - now eapply hty.
  - now eapply htm.
  - now eapply htyeq.
  - now eapply htmeq.
Qed.

End TypingSubst.
