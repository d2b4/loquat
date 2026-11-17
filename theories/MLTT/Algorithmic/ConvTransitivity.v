(** Bundled algorithmic conversion of the MLTT core is transitive,
    across convertible contexts.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Algorithmic/TypedConvPER.v at commit 9ca549d, its section
    Transitivity, without the Σ and identity cases.

    System: MLTT. Layer: algorithms.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTT.Syntax Require Import All.
From Loquat.MLTT Require Import GenericAll DeclarativeTyping DeclarativeInstances
  DeclarativeInduction AlgorithmicJudgments AlgorithmicInstances.
From Loquat.MLTT.TypingProperties Require Import DeclarativeProperties DeclarativeBoundaries PropertiesDefinition WeakDeclarativeInstance Boundary ConvCtx TypeInjectivity SubjectReduction NeutralConv DeclarativeInstance.
From Loquat.MLTT.Algorithmic Require Import BundledInstances BundledConv
  ConvProperties.
From Loquat.LibLogRel Require SubstSingle SubstStability.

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
      inversion Hconv as [| | | |???? Hwh]; subst ; clear Hconv.
      2: now inversion Hwh.
      econstructor.
      + eapply IHA ; tea.
      + eapply IHB ; tea.
        now econstructor.
    - intros * [_] * ? Hconv.
      inversion Hconv as [| | | |???? Hwh]; subst ; clear Hconv.
      2: now inversion Hwh.
      now constructor.
    - intros * [_] * ? Hconv.
      inversion Hconv as [| | | |???? Hwh]; subst ; clear Hconv.
      2: now inversion Hwh.
      now constructor.
    - intros * [_] * ? Hconv.
      inversion Hconv as [| | | |???? Hwh]; subst ; clear Hconv.
      2: now inversion Hwh.
      now constructor.
    - intros * ? HN ? IH ? ? ? * ? Hconv.
      inversion Hconv ; subst ; clear Hconv ; refold; cycle -1.
      1: econstructor ; tea ; now eapply IH.
      all: now inversion HN.
    - intros * Hin [_] * ? Hconv.
      inversion Hconv ; subst ; clear Hconv ; refold.
      split.
      + now econstructor.
      + eapply (SubstStability.in_ctx_conv_l (Γ := Δ)) in Hin as [? [Hin ]] ;
          [|boundary|now eapply boundary_ctx_conv_l; symmetry|tea].
        eapply in_ctx_inj in Hin.
        2: clear Hin ; tea.
        now subst.
    - intros * ? IHm ? IHt ? ? ? * ? Hconv.
      inversion Hconv as [|??????? Hm| |]; subst ; clear Hconv ; refold.
      eapply IHm in Hm as [? []%prod_ty_inj] ; tea.
      split.
      + econstructor ; tea.
        now eapply IHt.
      + SubstSingle.eapply_typing_subst1 de ; tea.
        econstructor.
        1: now eapply IHt.
        now symmetry.
    - intros * ? IHn ? IHP ? IHz ? IHs ? ? ? * ? Hconv.
      inversion Hconv as [| |????????? Hn|]; subst ; clear Hconv ; refold.
      eapply IHn in Hn as [? _] ; tea.
      split.
      + econstructor ; tea.
        * eapply IHP ; tea.
          econstructor ; tea.
          do 2 econstructor.
          boundary.
        * eapply IHz ; tea.
          symmetry.
          SubstSingle.eapply_typing_subst1 de.
          2: eapply IHP.
          do 2 econstructor.
          boundary.
        * eapply IHs ; tea.
          symmetry.
          destruct IHP.
          eapply elimSuccHypTy_conv ; tea.
          all: now boundary.
      + SubstSingle.eapply_typing_subst1 de ; tea.
        1: now eapply conv_neu_sound.
        eapply IHP.
    - intros * ? IHe ? IHP ? ? ? ? * ? Hconv.
      inversion Hconv as [| | |????? He]; subst ; clear Hconv ; refold.
      eapply IHe in He as [? _] ; tea.
      split.
      + econstructor ; tea.
        eapply IHP ; tea.
        econstructor ; tea.
        do 2 econstructor.
        boundary.
      + SubstSingle.eapply_typing_subst1 de ; tea.
        1: now eapply conv_neu_sound.
        eapply IHP.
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
      inversion Hconv as [| | | | | |????? Hne]; subst ; clear Hconv ; refold.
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
      inversion Hconv as [| | | | | |????? Hne]; subst ; clear Hconv ; refold.
      + now econstructor.
      + inversion Hne.
    - intros * [_] ? A' ? ? Hconvty Hconv.
      replace A' with tNat in * by whnf_type_eq Hconv Hconvty red_compl_nat_r.
      inversion Hconv as [| | | | | |????? Hne]; subst ; clear Hconv ; refold.
      2: now inversion Hne.
      now econstructor.
    - intros * ? IHt [] ? A' ? ? Hconvty Hconv.
      replace A' with tNat in * by whnf_type_eq Hconv Hconvty red_compl_nat_r.
      inversion Hconv as [| | | | | |????? Hne]; subst ; clear Hconv ; refold.
      2: now inversion Hne.
      now econstructor.
    - intros * [] ? A' ? ? Hconvty Hconv.
      replace A' with U in * by whnf_type_eq Hconv Hconvty red_compl_univ_r.
      inversion Hconv as [| | | | | |????? Hne]; subst ; clear Hconv ; refold.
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
    - intros * Hnconv IH ? ? ? ? * ? h Hconv.
      inversion Hconv ; subst ; clear Hconv ; refold.
      1-5: now inversion Hnconv.
      1: destruct H ;
          now unshelve eapply ty_conv_inj in h ; [now econstructor | now econstructor | cbn in *].
      econstructor ; tea.
      now eapply IH.
  Qed.

End Transitivity.
