(** Properties of typed algorithmic conversion of D5: the
    judgments meant for weak-head normal forms hold only of them, the
    type output by neutral conversion is unique, conversion is closed
    under expansion, and conversion of codes at a universe gives
    conversion of their decodings.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Algorithmic/TypedConvProperties.v at commit 9ca549d, its
    sections AlgoConvWh and AlgoConvDet and the lemmas
    algo_conv_ty_expand and algo_conv_tm_expand, as adapted for D2 in
    MLTTSigmaId.Algorithmic.ConvProperties. LogRel-Coq's section
    TermTypeConv, for a universe à la Russell, is replaced by
    algo_conv_neu_el and algo_conv_tm_el, written here.

    The file is D3's MLTTUniverses.Algorithmic.ConvProperties, with the cases
    of unit, booleans, sums and their codes added.

    System: MLTTTarget. Layer: algorithms.
    Dependencies: LibLogRel.Utils, MLTTTarget.Syntax.All,
    MLTTTarget.GenericAll, MLTTTarget.AlgorithmicJudgments,
    MLTTTarget.AlgorithmicInstances.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll AlgorithmicJudgments
  AlgorithmicInstances.

Import AlgorithmicTypedConvData.

(** ** Relation to weak-head normal forms *)

(** The judgments meant for weak-head normal forms or neutrals hold
    only of them. *)
Section AlgoConvWh.

  Let PTyEq (Γ : context) (A B : term) := True.
  Let PTyRedEq (Γ : context) (A B : term) :=
    isType A × isType B.
  Let PNeEq (Γ : context) (A t u : term) :=
    whne t × whne u.
  Let PNeRedEq (Γ : context) (A t u : term) :=
    [× whne t, whne u & whnf A].
  Let PTmEq (Γ : context) (A t u : term) := True.
  Let PTmRedEq (Γ : context) (A t u : term) :=
    [× whnf t, whnf u & isType A].

  Theorem algo_conv_wh :
    AlgoConvInductionConcl PTyEq PTyRedEq PNeEq PNeRedEq PTmEq PTmRedEq.
  Proof.
    subst PTyEq PTyRedEq PNeEq PNeRedEq PTmEq PTmRedEq; cbn.
    apply AlgoConvInduction.
    all: intros ; prod_splitter ; prod_hyp_splitter.
    all: try solve [now constructor].
    all: gen_typing.
  Qed.
End AlgoConvWh.

(** ** Determinism: there is at most one inferred type *)

Section AlgoConvDet.

Let PTyEq (Γ : context) (A B : term) := True.
Let PTyRedEq (Γ : context) (A B : term) := True.
Let PNeEq (Γ : context) (A t u : term) :=
  forall A' u', [Γ |-[al] t ~ u' ▹ A'] -> A' = A.
Let PNeRedEq (Γ : context) (A t u : term) :=
  forall A' u', [Γ |-[al] t ~h u' ▹ A'] -> A' = A.
Let PTmEq (Γ : context) (A t u : term) := True.
Let PTmRedEq (Γ : context) (A t u : term) := True.

Theorem algo_conv_det :
  AlgoConvInductionConcl PTyEq PTyRedEq PNeEq PNeRedEq PTmEq PTmRedEq.
Proof.
  subst PTyEq PTyRedEq PNeEq PNeRedEq PTmEq PTmRedEq; cbn.
  apply AlgoConvInduction.
  all: try easy.
  - intros * ? * Hconv.
    inversion Hconv ; subst ; clear Hconv.
    now eapply in_ctx_inj.
  - intros * ? IH ? ? ?? Hconv.
    inversion Hconv ; subst ; clear Hconv ; refold.
    apply IH in H6.
    now inversion H6.
  - intros * ? IH ?????? ?? Hconv.
    inversion Hconv ; subst ; clear Hconv ; refold.
    now reflexivity.
  - intros * ? IH ?? ?? Hconv.
    inversion Hconv ; subst ; clear Hconv ; refold.
    now reflexivity.
  - intros * ? IH ?? Hconv.
    inversion Hconv; subst; clear Hconv; refold.
    apply IH in H3.
    now inversion H3.
  - intros * ? IH ?? Hconv.
    inversion Hconv; subst; clear Hconv; refold.
    apply IH in H3.
    now inversion H3.
  - intros * _ * _ * _ * ? ? ? _ ? _ * Hconv.
    inversion Hconv; now subst.
  - intros * ???????? ?? Hconv.
    inversion Hconv; now subst.
  - intros; match goal with Hconv : [_ |-[al] tSumElim _ _ _ _ _ _ ~ _ ▹ _] |- _ =>
      inversion Hconv; now subst end.
  - intros * ? IH ?? Hconv.
    inversion Hconv; subst; clear Hconv; refold.
    apply IH in H3.
    now inversion H3.
  - intros * ? IH ???? Hconv.
    inversion Hconv ; subst ; clear Hconv ; refold.
    eapply IH in H2 as ->.
    now eapply whred_det.
Qed.

End AlgoConvDet.

(** ** Stability of algorithmic conversion by type/term expansion *)

Lemma algo_conv_ty_expand Γ A A' B B':
  [A ⤳* A'] -> [B ⤳* B'] -> [Γ |-[al] A' ≅ B'] -> [Γ |-[al] A ≅ B].
Proof.
  intros ?? Hconv.
  inversion Hconv ; subst ; clear Hconv ; refold.
  econstructor ; [..|eassumption].
  all: now etransitivity.
Qed.

Lemma algo_conv_tm_expand Γ A A' t t' u u':
  [A ⤳* A'] -> [t ⤳* t'] -> [u ⤳* u'] -> [Γ |-[al] t' ≅ u' : A'] -> [Γ |-[al] t ≅ u : A].
Proof.
  intros ??? Hconv.
  inversion Hconv ; subst ; clear Hconv ; refold.
  econstructor ; [..|eassumption].
  all: now etransitivity.
Qed.

(** ** Conversion of codes gives conversion of their decodings *)

(** A neutral code decodes to a neutral type, or, under lifts, to the
    decoding of the code they lift. *)
Lemma algo_conv_neu_el Γ m : forall n T,
  [Γ |-[al] m ~ n ▹ T] -> [Γ |-[al] tEl m ≅ tEl n].
Proof.
  induction m; intros u T Hconv;
    pose proof (Hwh := fst (snd (snd algo_conv_wh)) _ _ _ _ Hconv);
    destruct Hwh as [Hm Hu].
  all: try solve [eapply typeConvRed; [reflexivity | reflexivity |];
    econstructor; [constructor; [exact Hm | reflexivity] | | exact Hconv];
    constructor; [exact Hu |]; inversion Hconv; reflexivity].
  inversion Hconv; subst; clear Hconv; refold.
  inversion H2; subst; refold.
  inversion Hm; inversion Hu; subst.
  eapply algo_conv_ty_expand;
    [eapply redalg_one_step, elLift; tea | eapply redalg_one_step, elLift; tea |].
  eauto.
Qed.

Section ElConv.

  Let PTyEq (Γ : context) (A B : term) := True.
  Let PNeEq (Γ : context) (A t u : term) := True.
  Let PTmEq (Γ : context) (A t u : term) :=
    forall l, [A ⤳* U l] -> [Γ |-[al] tEl t ≅ tEl u].
  Let PTmRedEq (Γ : context) (A t u : term) :=
    forall l, A = U l -> [Γ |-[al] tEl t ≅ tEl u].

  Theorem algo_conv_tm_el :
    AlgoConvInductionConcl PTyEq PTyEq PNeEq PNeEq PTmEq PTmRedEq.
  Proof.
    subst PTyEq PNeEq PTmEq PTmRedEq.
    apply AlgoConvInduction.
    all: try solve [now constructor].
    all: try solve [intros; discriminate].
    - intros * ? ? ? Hconv IH ? ?.
      eapply algo_conv_ty_expand; [now eapply redalg_el | now eapply redalg_el |].
      eapply IH, whred_det; tea.
      2: gen_typing.
      eapply algo_conv_wh in Hconv as [].
      now gen_typing.
    - intros. eapply typeConvRed;
        [eapply redalg_one_step, elU | eapply redalg_one_step, elU | constructor].
    - intros. eapply typeConvRed;
        [eapply redalg_one_step, elNat | eapply redalg_one_step, elNat | constructor].
    - intros. eapply typeConvRed;
        [eapply redalg_one_step, elEmpty | eapply redalg_one_step, elEmpty
        | constructor].
    - intros * ? IHa ? IHb **.
      eapply typeConvRed;
        [eapply redalg_one_step, elProd | eapply redalg_one_step, elProd |].
      constructor; [eapply IHa | eapply IHb]; reflexivity.
    - intros * ? IHa ? IHb **.
      eapply typeConvRed;
        [eapply redalg_one_step, elSig | eapply redalg_one_step, elSig |].
      constructor; [eapply IHa | eapply IHb]; reflexivity.
    - intros * ? IHa ? _ ? _ **.
      eapply typeConvRed;
        [eapply redalg_one_step, elId | eapply redalg_one_step, elId |].
      constructor; [eapply IHa; reflexivity | tea | tea].
    - intros. eapply typeConvRed;
        [eapply redalg_one_step, elUnit | eapply redalg_one_step, elUnit
        | constructor].
    - intros. eapply typeConvRed;
        [eapply redalg_one_step, elBool | eapply redalg_one_step, elBool
        | constructor].
    - intros * ? IHa ? IHb **.
      eapply typeConvRed;
        [eapply redalg_one_step, elSum | eapply redalg_one_step, elSum |].
      constructor; [eapply IHa | eapply IHb]; reflexivity.
    - intros * Hconv **. now eapply algo_conv_neu_el.
  Qed.

End ElConv.
