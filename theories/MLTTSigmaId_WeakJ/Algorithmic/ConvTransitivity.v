(** Bundled algorithmic conversion of D2-W is transitive,
    across convertible contexts. The file is over 250 lines and stays
    whole, as one subject.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Algorithmic/TypedConvPER.v at commit 9ca549d, its section
    Transitivity, as adapted in MLTTSigmaId/Algorithmic/ConvTransitivity.v. J compares its
    parameters and last argument by conversion, so its case needs no
    inversion of the type of its last argument; it and the case of
    tIdElimComp are written here.

    System: MLTTSigmaId_WeakJ. Layer: algorithms.
    Dependencies: LibLogRel.Utils, MLTTSigmaId_WeakJ.Syntax.All,
    MLTTSigmaId_WeakJ.GenericAll, MLTTSigmaId_WeakJ.DeclarativeTyping,
    MLTTSigmaId_WeakJ.DeclarativeInstances,
    MLTTSigmaId_WeakJ.DeclarativeInduction,
    MLTTSigmaId_WeakJ.AlgorithmicJudgments,
    MLTTSigmaId_WeakJ.AlgorithmicInstances,
    MLTTSigmaId_WeakJ.TypingProperties.DeclarativeProperties,
    MLTTSigmaId_WeakJ.TypingProperties.DeclarativeBoundaries,
    MLTTSigmaId_WeakJ.TypingProperties.PropertiesDefinition,
    MLTTSigmaId_WeakJ.TypingProperties.SubstConsequences,
    MLTTSigmaId_WeakJ.TypingProperties.Stability,
    MLTTSigmaId_WeakJ.TypingProperties.Boundary,
    MLTTSigmaId_WeakJ.TypingProperties.ConvCtx,
    MLTTSigmaId_WeakJ.TypingProperties.TypeInjectivity,
    MLTTSigmaId_WeakJ.TypingProperties.SubjectReduction,
    MLTTSigmaId_WeakJ.TypingProperties.WhClassification,
    MLTTSigmaId_WeakJ.TypingProperties.NeutralConv,
    MLTTSigmaId_WeakJ.TypingProperties.NeutralConvPER,
    MLTTSigmaId_WeakJ.TypingProperties.DeclarativeInstance,
    MLTTSigmaId_WeakJ.Algorithmic.BundledInstances,
    MLTTSigmaId_WeakJ.Algorithmic.BundledConv,
    MLTTSigmaId_WeakJ.Algorithmic.ConvSoundness,
    MLTTSigmaId_WeakJ.Algorithmic.ConvProperties,
    MLTTSigmaId_WeakJ.Algorithmic.ConvConvAlgo, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTSigmaId_WeakJ.Syntax Require Import All.
From Loquat.MLTTSigmaId_WeakJ Require Import GenericAll DeclarativeTyping DeclarativeInstances
  DeclarativeInduction AlgorithmicJudgments AlgorithmicInstances.
From Loquat.MLTTSigmaId_WeakJ.TypingProperties Require Import DeclarativeProperties
  DeclarativeBoundaries PropertiesDefinition SubstConsequences Stability
  Boundary
  ConvCtx TypeInjectivity SubjectReduction WhClassification NeutralConv
  NeutralConvPER DeclarativeInstance.
From Loquat.MLTTSigmaId_WeakJ.Algorithmic Require Import BundledInstances BundledConv
  ConvSoundness ConvProperties ConvConvAlgo.

Import DeclarativeTypingProperties AlgorithmicTypedConvData
  BundledTypingData.

(** ** Transitivity *)

Section Transitivity.
  Context `{!TypingSubst de} `{!TypeReductionComplete de} `{!TypeConstructorsInj de}.

  Let PTyEq (Γ : context) (A B : term) := forall Δ C,
    [|-[de] Γ ≅ Δ] ->
    [Δ |-[al] B ≅ C] ->
    [Γ |-[al] A ≅ C].
  Let PTyRedEq (Γ : context) (A B : term) := forall Δ C,
    [|-[de] Γ ≅ Δ] ->
    [Δ |-[al] B ≅h C] ->
    [Γ |-[al] A ≅h C].
  Let PNeEq (Γ : context) (A t u : term) := forall Δ v A',
    [|-[de] Γ ≅ Δ] ->
    [Δ |-[al] u ~ v ▹ A'] ->
    [Γ |-[al] t ~ v ▹ A] × [Γ |-[de] A ≅ A'].
  Let PNeRedEq (Γ : context) (A t u : term) := forall Δ A' v,
    [|-[de] Γ ≅ Δ] ->
    [Δ |-[al] u ~h v ▹ A'] ->
    [Γ |-[al] t ~h v ▹ A] × [Γ |-[de] A ≅ A'].
  Let PTmEq (Γ : context) (A t u : term) := forall Δ A' v,
    [|-[de] Γ ≅ Δ] ->
    [Γ |-[de] A' ≅ A] ->
    [Δ |-[al] u ≅ v : A'] ->
    [Γ |-[al] t ≅ v : A].
  Let PTmRedEq (Γ : context) (A t u : term) := forall Δ A' v,
    [|-[de] Γ ≅ Δ] ->
    [Γ |-[de] A' ≅ A] ->
    [Δ |-[al] u ≅h v : A'] ->
    [Γ |-[al] t ≅h v : A].

  (** A conversion at the universe or at natural numbers whose type
      is convertible to it has that type. *)
  Ltac whnf_type_eq Hconv Hconvty red_compl :=
    eapply algo_conv_wh in Hconv as [];
    symmetry;
    eapply red_whnf; [|gen_typing];
    now eapply red_compl, redty_red in Hconvty.

  Theorem algo_conv_trans :
  BundledConvInductionConcl PTyEq PTyRedEq PNeEq PNeRedEq PTmEq PTmRedEq.
  Proof.
    subst PTyEq PTyRedEq PNeEq PNeRedEq PTmEq PTmRedEq.
    apply BundledConvInduction.
    - intros ? ? ? ? B' ? ? Hconv IH ? ? ? * ? Hconv'.
      inversion Hconv' as [????? ?? Hconv'']; subst ; clear Hconv'.
      assert (A'0 = B') as ->.
      {
        eapply whred_det ; tea.
        - eapply algo_conv_wh in Hconv'' as [] ; gen_typing.
        - eapply algo_conv_wh in Hconv as [] ; gen_typing.
      }
      econstructor ; tea.
      eapply IH ; tea.
    - intros * ? [IHA ] ? IHB ? ? ? * ? Hconv.
      inversion Hconv as [| | | | | |???? Hwh]; subst ; clear Hconv.
      2: now inversion Hwh.
      econstructor.
      + eapply IHA ; tea.
      + eapply IHB ; tea.
        now econstructor.
    - intros * [_] * ? Hconv.
      inversion Hconv as [| | | | | |???? Hwh]; subst ; clear Hconv.
      2: now inversion Hwh.
      now constructor.
    - intros * [_] * ? Hconv.
      inversion Hconv as [| | | | | |???? Hwh]; subst ; clear Hconv.
      2: now inversion Hwh.
      now constructor.
    - intros * [_] * ? Hconv.
      inversion Hconv as [| | | | | |???? Hwh]; subst ; clear Hconv.
      2: now inversion Hwh.
      now constructor.
    - intros * ? [IHA ] ? IHB ? ? ? * ? Hconv.
      inversion Hconv as [| | | | | |???? Hwh]; subst ; clear Hconv.
      2: now inversion Hwh.
      econstructor.
      + eapply IHA ; tea.
      + eapply IHB ; tea.
        now econstructor.
    - intros * ? [ihA] ? [ihx] ? [ihy] ??? * ? hconv.
      inversion hconv as [| | | | | |???? Hwh]; subst; clear hconv; refold.
      2: now inversion Hwh.
      econstructor.
      + now eapply ihA.
      + eapply ihx; tea; now symmetry.
      + eapply ihy; tea; now symmetry.
    - intros * ? HN ? IH ? ? ? * ? Hconv.
      inversion Hconv ; subst ; clear Hconv ; refold; cycle -1.
      1: econstructor ; tea ; now eapply IH.
      all: now inversion HN.
    - intros * Hin [_] * ? Hconv.
      inversion Hconv ; subst ; clear Hconv ; refold.
      split.
      + now econstructor.
      + eapply in_ctx_conv_l in Hin as [? [Hin ]]; tea.
        eapply in_ctx_inj in Hin.
        2: clear Hin ; tea.
        now subst.
    - intros * ? IHm ? IHt ? ? ? * ? Hconv.
      inversion Hconv as [|??????? Hm| | | | | |]; subst ; clear Hconv ; refold.
      eapply IHm in Hm as [? []%prod_ty_inj] ; tea.
      split.
      + econstructor ; tea.
        now eapply IHt.
      + eapply typing_subst1 ; tea.
        econstructor.
        1: now eapply IHt.
        now symmetry.
    - intros * ? IHn ? IHP ? IHz ? IHs ? ? ? * ? Hconv.
      inversion Hconv as [| |????????? Hn| | | | |]; subst ; clear Hconv ; refold.
      eapply IHn in Hn as [? _] ; tea.
      split.
      + econstructor ; tea.
        * eapply IHP ; tea.
          econstructor ; tea.
          do 2 econstructor.
          boundary.
        * eapply IHz ; tea.
          symmetry.
          eapply typing_subst1.
          2: eapply IHP.
          do 2 econstructor.
          boundary.
        * eapply IHs ; tea.
          symmetry.
          destruct IHP.
          eapply elimSuccHypTy_conv ; tea.
          all: now boundary.
      + eapply typing_subst1 ; tea.
        1: now eapply conv_neu_sound.
        eapply IHP.
    - intros * ? IHe ? IHP ? ? ? ? * ? Hconv.
      inversion Hconv as [| | |????? He| | | |]; subst ; clear Hconv ; refold.
      eapply IHe in He as [? _] ; tea.
      split.
      + econstructor ; tea.
        eapply IHP ; tea.
        econstructor ; tea.
        do 2 econstructor.
        boundary.
      + eapply typing_subst1 ; tea.
        1: now eapply conv_neu_sound.
        eapply IHP.
    - intros * ? [ih ?] [] * ? hconv.
      inversion hconv; subst; clear hconv; refold.
      edestruct ih as [? []%sig_ty_inj]; tea.
      split; [now econstructor|now symmetry].
    - intros * ? [ih ?] [] * ? hconv.
      inversion hconv; subst; clear hconv; refold.
      edestruct ih as [? []%sig_ty_inj]; tea.
      split; [now econstructor|].
      eapply typing_subst1; tea.
      econstructor.
      now eapply conv_neu_sound.
    - intros * ? [ihA cA] ? [ihx cx] ? [ihP cP] ? [ihhr chr] ? [ihy cy] ? [ihe ce] [hm hn] * HΔ hconv.
      inversion hconv; subst; clear hconv; refold.
      assert [Γ |-[de] P[e .: y..] ≅ P'[e' .: y'..]] as hPe.
      {
        edestruct (typing_subst2 (Γ := Γ) (A := A) (B := tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)))
          as [_ hsub]; [boundary|].
        eapply hsub; tea.
        eapply convtm_meta_conv; [tea| now bsimpl | reflexivity].
      }
      assert [Γ |-[de] P[tRefl A x .: x..] ≅ P'[tRefl A' x' .: x'..]] as hPr.
      {
        edestruct (typing_subst2 (Γ := Γ) (A := A) (B := tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)))
          as [_ hsub]; [boundary|].
        eapply hsub; tea.
        eapply (convtm_meta_conv _ _ _ _ (tId A x x)); [| now bsimpl | reflexivity].
        now econstructor.
      }
      split.
      1: econstructor.
      + eapply ihA; [exact HΔ| eassumption].
      + eapply ihx; [exact HΔ| now symmetry| eassumption].
      + eapply ihP; [| eassumption].
        symmetry; eapply idElimMotiveCtxConv; tea.
      + eapply ihhr; [exact HΔ| now symmetry| eassumption].
      + eapply ihy; [exact HΔ| now symmetry| eassumption].
      + eapply ihe; [exact HΔ| | eassumption].
        symmetry; now econstructor.
      + exact hPe.
    - intros * ? [ihA cA] ? [ihx cx] ? [ihP cP] ? [ihhr chr] [hm hn] * HΔ hconv.
      inversion hconv; subst; clear hconv; refold.
      assert [Γ |-[de] P[tRefl A x .: x..] ≅ P'[tRefl A' x' .: x'..]] as hPr.
      {
        edestruct (typing_subst2 (Γ := Γ) (A := A) (B := tId A⟨@wk1 Γ A⟩ x⟨@wk1 Γ A⟩ (tRel 0)))
          as [_ hsub]; [boundary|].
        eapply hsub; tea.
        eapply (convtm_meta_conv _ _ _ _ (tId A x x)); [| now bsimpl | reflexivity].
        now econstructor.
      }
      split.
      1: econstructor.
      + eapply ihA; [exact HΔ| eassumption].
      + eapply ihx; [exact HΔ| now symmetry| eassumption].
      + eapply ihP; [| eassumption].
        symmetry; eapply idElimMotiveCtxConv; tea.
      + eapply ihhr; [exact HΔ| now symmetry| eassumption].
      + eapply TypeIdCong; tea.
        eapply TermIdElim; refold; first [eassumption | boundary | now eapply TermReflCong].
    - intros * ? IH ? ? ? ? ? * ? Hconv.
      inversion Hconv ; subst ; clear Hconv ; refold.
      edestruct IH as [[? HconvA] ?] ; tea.
      split.
      1: now econstructor.
      etransitivity ; [|etransitivity].
      1: symmetry.
      1,3: eapply RedConvTyC, subject_reduction_type ; tea ; boundary.
      eassumption.
    - intros * ? ? Hu Ht' IHt ? ? ? * ? HconvA Hconv.
      inversion Hconv as [??????? ?? Hu' Hconv']; subst ; clear Hconv ; refold.
      eapply whred_det in Hu ; tea.
      2,3: now eapply algo_conv_wh in Hconv' as [], Ht' as [].
      subst.
      econstructor ; tea.
      eapply IHt ; tea.
      etransitivity ; [|etransitivity].
      1: symmetry.
      1,3: eapply RedConvTyC, subject_reduction_type ; tea ; boundary.
      eassumption.
    - intros * ? [IHA HpostA] ? IHB [] ? A'' ? HΓ Hconvty Hconv.
      replace A'' with U in * by whnf_type_eq Hconv Hconvty red_compl_univ_r.
      inversion Hconv as [| | | | | | | | | |????? Hne]; subst ; clear Hconv ; refold.
      2: now inversion Hne.
      econstructor.
      1: now eapply IHA.
      eapply IHB.
      3: eassumption.
      + econstructor ; tea. now econstructor.
      + do 3 econstructor.
        * now symmetry in HΓ ; boundary.
        * econstructor.
          boundary.
    - intros * [_] ? A' ? ? Hconvty Hconv.
      replace A' with U in * by whnf_type_eq Hconv Hconvty red_compl_univ_r.
      inversion Hconv as [| | | | | | | | | |????? Hne]; subst ; clear Hconv ; refold.
      + now econstructor.
      + inversion Hne.
    - intros * [_] ? A' ? ? Hconvty Hconv.
      replace A' with tNat in * by whnf_type_eq Hconv Hconvty red_compl_nat_r.
      inversion Hconv as [| | | | | | | | | |????? Hne]; subst ; clear Hconv ; refold.
      2: now inversion Hne.
      now econstructor.
    - intros * ? IHt [] ? A' ? ? Hconvty Hconv.
      replace A' with tNat in * by whnf_type_eq Hconv Hconvty red_compl_nat_r.
      inversion Hconv as [| | | | | | | | | |????? Hne]; subst ; clear Hconv ; refold.
      2: now inversion Hne.
      now econstructor.
    - intros * [] ? A' ? ? Hconvty Hconv.
      replace A' with U in * by whnf_type_eq Hconv Hconvty red_compl_univ_r.
      inversion Hconv as [| | | | | | | | | |????? Hne]; subst ; clear Hconv ; refold.
      2: now inversion Hne.
      now econstructor.
    - intros * ? ? ? IH [] * ? h Hconv.
      inversion Hconv ; subst ; clear Hconv ; refold.
      all: try match goal with H : isPosType _ |- _ => destruct H end.
      all: try solve [now unshelve eapply ty_conv_inj in h ; [econstructor | econstructor | cbn in *]].
      eapply prod_ty_inj in h as [].
      econstructor ; tea.
      eapply IH ; tea.
      now econstructor.
    - intros * ? [IHA HpostA] ? IHB [] ? A'' ? HΓ Hconvty Hconv.
      replace A'' with U in * by whnf_type_eq Hconv Hconvty red_compl_univ_r.
      inversion Hconv as [| | | | | | | | | |????? Hne]; subst ; clear Hconv ; refold.
      2: now inversion Hne.
      econstructor.
      1: now eapply IHA.
      eapply IHB.
      3: eassumption.
      + econstructor ; tea. now econstructor.
      + do 3 econstructor.
        * now symmetry in HΓ ; boundary.
        * econstructor.
          boundary.
    - intros * ? ? ? [ihFst] ? ihSnd [] * ? h Hconv.
      inversion Hconv ; subst ; clear Hconv ; refold.
      all: try match goal with H : isPosType _ |- _ => destruct H end.
      all: try solve [now unshelve eapply ty_conv_inj in h ; [econstructor | econstructor | cbn in *]].
      eapply sig_ty_inj in h as [].
      econstructor ; tea.
      1: eapply ihFst ; tea; now econstructor.
      eapply ihSnd; tea.
      eapply typing_subst1; tea.
      symmetry.
      now econstructor.
    - intros * ? [ihA] ? [ihx] ? [ihy] ??? * ? r%red_compl_univ_r hconv.
      inversion hconv; subst; clear hconv.
      1,2: unshelve epose proof (redty_whnf r _); try constructor; congruence.
      2: refold; match goal with H : [_ |-[al] _ ~ _ ▹ _] |- _ =>
        apply algo_conv_wh in H as [? _] end; inv_whne.
      econstructor; tea.
      * eapply ihA; tea; do 2 econstructor; boundary.
      * eapply ihx; tea; econstructor; now symmetry.
      * eapply ihy; tea; econstructor; now symmetry.
    - intros * ??? * ? [? [? [? [r]]]]%red_compl_id_r hconv.
      inversion hconv; subst; clear hconv; refold.
      1,2: unshelve epose proof (redty_whnf r _); try constructor; congruence.
      2: refold; match goal with H : [_ |-[al] _ ~ _ ▹ _] |- _ =>
        apply algo_conv_wh in H as [? _] end; inv_whne.
      econstructor.
    - intros * Hnconv IH ? ? ? ? * ? h Hconv.
      inversion Hconv ; subst ; clear Hconv ; refold.
      1-5,7,9,10: now inversion Hnconv.
      1,2: destruct H ;
          now unshelve eapply ty_conv_inj in h ; [now econstructor | now econstructor | cbn in *].
      econstructor ; tea.
      now eapply IH.
  Qed.

End Transitivity.
