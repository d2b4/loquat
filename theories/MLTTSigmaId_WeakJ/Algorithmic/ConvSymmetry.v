(** Bundled algorithmic conversion of D2-W is symmetric,
    across convertible contexts; neutral conversion may then output a
    different, convertible type. The file is over 250 lines and stays
    whole, as one subject.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Algorithmic/TypedConvPER.v at commit 9ca549d, its section
    Symmetry, as adapted in MLTTSigmaId/Algorithmic/ConvSymmetry.v. J compares its
    parameters and last argument by conversion, so its case needs no
    inversion of the type of its last argument; it and the case of
    tIdElimComp are written here.

    System: MLTTSigmaId_WeakJ. Layer: algorithms.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll DeclarativeTyping
  DeclarativeInduction AlgorithmicInstances.
From Loquat.MLTTSigmaId_WeakJ.TypingProperties Require Import
  DeclarativeBoundaries PropertiesDefinition WeakDeclarativeInstance
  Boundary ConvCtx TypeInjectivity SubjectReduction WhClassification NeutralConv
  DeclarativeInstance.
From Loquat.MLTTSigmaId_WeakJ.Algorithmic Require Import BundledInstances BundledConv
  ConvSoundness ConvProperties ConvConvAlgo.
From Loquat.LibLogRel Require SubstStability SubstSingle SubstElimSucc.

Import DeclarativeTypingProperties AlgorithmicTypedConvData
  BundledTypingData.

(** ** Symmetry *)

Section Symmetry.
  Context `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de}.

  Let PTyEq (Γ : context) (A B : term) := forall Δ,
    [|-[de] Γ ≅ Δ] ->
    [Δ |-[al] B ≅ A].
  Let PTyRedEq (Γ : context) (A B : term) := forall Δ,
    [|-[de] Γ ≅ Δ] ->
    [Δ |-[al] B ≅h A].
  Let PNeEq (Γ : context) (A t u : term) := forall Δ,
    [|-[de] Γ ≅ Δ] ->
    ∑ A', [Δ |-[al] u ~ t ▹ A'] × [Δ |-[de] A ≅ A'].
  Let PNeRedEq (Γ : context) (A t u : term) := forall Δ,
    [|-[de] Γ ≅ Δ] ->
    ∑ A', [Δ |-[al] u ~h t ▹ A'] × [Δ |-[de] A ≅ A'].
  Let PTmEq (Γ : context) (A t u : term) := forall Δ,
    [|-[de] Γ ≅ Δ] ->
    [Δ |-[al] u ≅ t : A].
  Let PTmRedEq (Γ : context) (A t u : term) := forall Δ,
    [|-[de] Γ ≅ Δ] ->
    [Δ |-[al] u ≅h t : A].

  Theorem algo_conv_sym :
  BundledConvInductionConcl PTyEq PTyRedEq PNeEq PNeRedEq PTmEq PTmRedEq.
  Proof.
    subst PTyEq PTyRedEq PNeEq PNeRedEq PTmEq PTmRedEq.
    apply BundledConvInduction.
    - intros.
      econstructor ; refold.
      all: intuition eauto.
    - intros * ? IHA ? IHB  **.
      econstructor.
      1: now intuition eauto.
      eapply IHB.
      econstructor ; tea.
      eapply IHA.
    - now econstructor.
    - intros.
      now econstructor.
    - intros.
      now econstructor.
    - intros * ? ihA ? ihB **.
      econstructor.
      1: now eapply ihA.
      eapply ihB.
      econstructor; tea.
      now eapply ihA.
    - intros * ? ihA ? [ihx] ? [ihy] [[]%id_ty_inv []%id_ty_inv] * ?.
      econstructor.
      + now eapply ihA.
      + eapply algo_conv_conv.
        * eapply ihx; tea.
        * now eapply conv_ctx_refl_r.
        * pose proof H as ?%algo_conv_sound;try boundary.
          now eapply stability.
        * eapply stability; [| now symmetry].
          eapply wfTermConv; refold; tea.
          now symmetry.
        * now eapply stability.
      + eapply algo_conv_conv.
        * eapply ihy; tea.
        * now eapply conv_ctx_refl_r.
        * pose proof H as ?%algo_conv_sound;try boundary.
          now eapply stability.
        * eapply stability; [| now symmetry].
          eapply wfTermConv; refold; tea.
          now symmetry.
        * now eapply stability.
    - intros * ?? ? IHM  **.
      edestruct IHM as [[U' [IHM' HconvM]] ?] ; tea.
      now econstructor.
    - intros * HΓ **.
      eapply (SubstStability.in_ctx_conv_l (Γ := Δ)) in HΓ as [? []] ;
        [|boundary|now eapply boundary_ctx_conv_l; symmetry|tea].
      eexists ; split.
      1: now econstructor.
      now eapply stability.
    - intros * ? IHm ? [IHt Hwft]  **.
      edestruct IHm as [[? [IHm' (?&?&[->])%conv_prod_l]] ?] ; tea ; clear IHm.
      2:{
        eapply type_isType.
        1: boundary.
        now eapply algo_conv_wh in IHm' as [].
      }
      eexists ; split.
      + econstructor.
        1: eassumption.
        eapply algo_conv_conv.
        * now eapply IHt.
        * now eapply conv_ctx_refl_r.
        * now symmetry.
        * eapply stability.
          2: now symmetry.
          boundary.
        * eapply stability.
          2: now symmetry.
          boundary.
      + SubstSingle.eapply_typing_subst1 de ; tea.
        econstructor.
        2: now symmetry.
        eapply stability ; tea.
        now symmetry.
    - intros * ? IHn ? IHP ? IHz ? IHs **.
      edestruct IHn as [[? [IHn' ->%conv_nat_l]] ?] ; tea ; clear IHn.
      2:{
        eapply type_isType.
        1: boundary.
        now eapply algo_conv_wh in IHn' as [].
      }
      eexists ; split.
      1: econstructor ; tea.
      + eapply IHP.
        econstructor ; tea.
        econstructor.
        boundary.
      + eapply algo_conv_conv.
        * now eapply IHz.
        * now eapply conv_ctx_refl_r.
        * eapply stability.
          2: now symmetry.
          SubstSingle.eapply_typing_subst1 de.
          2: eapply IHP.
          do 2 econstructor.
          boundary.
        * eapply stability.
          2: now symmetry.
          destruct IHz.
          now boundary.
        * eapply stability.
          2: now symmetry.
          destruct IHz.
          now boundary.
      + eapply algo_conv_conv.
        * now eapply IHs.
        * now eapply conv_ctx_refl_r.
        * eapply stability.
          2: now symmetry.
          destruct IHP.
          eapply SubstElimSucc.elimSuccHypTy_conv ; tea.
          all: now boundary.
        * eapply stability.
          2: now symmetry.
          destruct IHs.
          boundary.
        * eapply stability.
          2: now symmetry.
          destruct IHs.
          boundary.
      + SubstSingle.eapply_typing_subst1 de.
        * eapply stability.
          1: now apply conv_neu_sound.
          now symmetry.
        * eapply stability.
          1: now eapply IHP.
          symmetry.
          econstructor ; tea.
          do 2 econstructor.
          boundary.
    - intros * ? IHe ? IHP **.
      edestruct IHe as [[? [IHe' ->%conv_empty_l]] ?] ; tea ; clear IHe.
      2:{
        eapply type_isType.
        1: boundary.
        now eapply algo_conv_wh in IHe' as [].
      }
      eexists ; split.
      1: econstructor ; tea.
      + eapply IHP.
        econstructor ; tea.
        do 2 econstructor.
        boundary.
      + SubstSingle.eapply_typing_subst1 de.
        * eapply stability.
          1: now apply conv_neu_sound.
          now symmetry.
        * eapply stability.
          1: now eapply IHP.
          symmetry.
          econstructor ; tea.
          do 2 econstructor.
          boundary.
    - intros * ? [ih ?] **.
      edestruct ih as [? [hconv (?&?&[])%conv_sig_l]]; tea; subst.
      2:{
        eapply type_isType.
        1: boundary.
        now eapply algo_conv_wh in hconv as [].
      }
      eexists; split.
      1: now econstructor.
      now symmetry.
    - intros * ? [ih ?] **.
      edestruct ih as [? [hconv (?&?&[])%conv_sig_l]]; tea; subst.
      2:{
        eapply type_isType.
        1: boundary.
        now eapply algo_conv_wh in hconv as [].
      }
      eexists; split.
      1: now econstructor.
      SubstSingle.eapply_typing_subst1 de; tea.
      econstructor.
      eapply stability.
      1: now apply conv_neu_sound.
      now symmetry.
    - intros * ? [ihA cA] ? [ihx cx] ? [ihP cP] ? [ihhr chr] ? [ihy cy] ? [ihe ce] [hm hn] Δ HΔ.
      assert [Γ |-[de] P[e .: y..] ≅ P'[e' .: y'..]] as hPe.
      {
        edestruct (SubstSingle.typing_subst2 (ta := de)
          (Γ := Γ) (A := A) (B := tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)))
          as [_ hsub]; [boundary|].
        eapply hsub; tea.
        eapply convtm_meta_conv; [tea| now bsimpl | reflexivity].
      }
      assert [Γ |-[de] P[tRefl A x .: x..] ≅ P'[tRefl A' x' .: x'..]] as hPr.
      {
        edestruct (SubstSingle.typing_subst2 (ta := de)
          (Γ := Γ) (A := A) (B := tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)))
          as [_ hsub]; [boundary|].
        eapply hsub; tea.
        eapply (convtm_meta_conv _ _ _ _ (tId A x x)); [| now bsimpl | reflexivity].
        now econstructor.
      }
      eexists; split.
      1: econstructor.
      + now eapply ihA.
      + eapply algo_conv_conv.
        * eapply ihx; tea.
        * now eapply conv_ctx_refl_r.
        * eapply stability; [tea|now symmetry].
        * eapply stability; [boundary|now symmetry].
        * eapply stability; [boundary|now symmetry].
      + eapply ihP.
        symmetry; eapply idElimMotiveCtxConv; tea.
      + eapply algo_conv_conv.
        * eapply ihhr; tea.
        * now eapply conv_ctx_refl_r.
        * eapply stability; [tea|now symmetry].
        * eapply stability; [boundary|now symmetry].
        * eapply stability; [boundary|now symmetry].
      + eapply algo_conv_conv.
        * eapply ihy; tea.
        * now eapply conv_ctx_refl_r.
        * eapply stability; [tea|now symmetry].
        * eapply stability; [boundary|now symmetry].
        * eapply stability; [boundary|now symmetry].
      + eapply algo_conv_conv.
        * eapply ihe; tea.
        * now eapply conv_ctx_refl_r.
        * eapply stability; [|now symmetry].
          now econstructor.
        * eapply stability; [boundary|now symmetry].
        * eapply stability; [boundary|now symmetry].
      + eapply stability; [tea|now symmetry].
    - intros * ? [ihA cA] ? [ihx cx] ? [ihP cP] ? [ihhr chr] [hm hn] Δ HΔ.
      assert [Γ |-[de] P[tRefl A x .: x..] ≅ P'[tRefl A' x' .: x'..]] as hPr.
      {
        edestruct (SubstSingle.typing_subst2 (ta := de)
          (Γ := Γ) (A := A) (B := tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)))
          as [_ hsub]; [boundary|].
        eapply hsub; tea.
        eapply (convtm_meta_conv _ _ _ _ (tId A x x)); [| now bsimpl | reflexivity].
        now econstructor.
      }
      eexists; split.
      1: econstructor.
      + now eapply ihA.
      + eapply algo_conv_conv.
        * eapply ihx; tea.
        * now eapply conv_ctx_refl_r.
        * eapply stability; [tea|now symmetry].
        * eapply stability; [boundary|now symmetry].
        * eapply stability; [boundary|now symmetry].
      + eapply ihP.
        symmetry; eapply idElimMotiveCtxConv; tea.
      + eapply algo_conv_conv.
        * eapply ihhr; tea.
        * now eapply conv_ctx_refl_r.
        * eapply stability; [tea|now symmetry].
        * eapply stability; [boundary|now symmetry].
        * eapply stability; [boundary|now symmetry].
      + eapply stability; [|now symmetry].
        eapply TypeIdCong; tea.
        eapply TermIdElim; refold; first [eassumption | boundary | now eapply TermReflCong].
    - intros * ? IHm  **.
      edestruct IHm as [[A'' [IHm' Hconv]] ?] ; tea ; clear IHm.
      assert [Δ |-[de] A' ≅ A''] as Hconv'.
      {
        etransitivity ; tea.
        symmetry.
        eapply RedConvTyC, subject_reduction_type ; tea.
        eapply stability.
        2: now symmetry.
        boundary.
      }
      pose proof Hconv' as [? []]%red_ty_complete_l.
      2: now eapply type_isType ; boundary.
      eexists ; split.
      + econstructor.
        * eassumption.
        * now eapply redty_red.
        * gen_typing.
      + etransitivity ; tea.
        now eapply RedConvTyC.
    - intros.
      econstructor ; refold.
      all: intuition eauto.
    - intros * ? IHA ? IHB **.
      econstructor.
      1: now eapply IHA.
      eapply IHB.
      econstructor ; tea.
      now econstructor ; intuition eauto.
    - now econstructor.
    - now econstructor.
    - intros * ? IH **.
      econstructor.
      now eapply IH.
    - now econstructor.
    - intros * ? ? ? IH [Hf] **.
      econstructor.
      1-2: assumption.
      eapply IH.
      econstructor ; tea.
      eapply boundary, prod_ty_inv in Hf as [].
      now econstructor.
    - intros * ? ihA ? ihB ? ihSig **.
      econstructor.
      1: now eapply ihA.
      eapply ihB; econstructor; tea.
      econstructor; now eapply ihA.
    - intros * ??? [ihFst] ? [ihSnd] [ihp ihq] **.
      econstructor; tea.
      1: now eapply ihFst.
      assert [Δ |-[ de ] B[(tFst p)..] ≅ B[(tFst q)..]]. 1:{
        eapply stability; [|now symmetry].
        SubstSingle.eapply_typing_subst1 de; tea.
        eapply boundary, sig_ty_inv in ihp as [].
        now econstructor.
      }
      eapply algo_conv_conv.
      * eapply ihSnd; tea.
      * eapply SubstStability.ctx_refl; now boundary.
      * tea.
      * eapply wfTermConv; refold.
        1: eapply stability.
        2,3: now symmetry.
        now econstructor.
      * eapply stability; [now econstructor| now symmetry].
    - intros * ? [ihA] ? [ihx] ? [ihy] [[? [[->]]]%termGen' [? [[->]]]%termGen'] * ?.
      econstructor.
      + now eapply ihA.
      + eapply algo_conv_conv.
        * eapply ihx; tea.
        * now eapply conv_ctx_refl_r.
        * constructor.
          pose proof H as ?%algo_conv_sound;try boundary.
          now eapply stability.
        * eapply stability; [| now symmetry].
          eapply wfTermConv; refold; tea.
          symmetry; now econstructor.
        * now eapply stability.
      + eapply algo_conv_conv.
        * eapply ihy; tea.
        * now eapply conv_ctx_refl_r.
        * pose proof H as ?%algo_conv_sound;try boundary.
          econstructor; now eapply stability.
        * eapply stability; [| now symmetry].
          eapply wfTermConv; refold; tea.
          econstructor; now symmetry.
        * now eapply stability.
    - econstructor.
    - intros * ? IH  **.
      edestruct IH as [[? []] ?] ; tea.
      now econstructor.
  Qed.

End Symmetry.
