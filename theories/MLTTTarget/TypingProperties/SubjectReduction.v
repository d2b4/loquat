(** Subject reduction for D5: a well-typed term is convertible to every
    term it weak-head reduces to, and so typed-reduces to it, and
    likewise for types, from the one-step cases subject_reduction_one
    and subject_reduction_one_type. D5's logical relation is in
    [Prop], so the conversions are [inhabited] statements.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/TypingProperties/TypeInjectivityConsequences.v at commit
    9ca549d, its section SubjectReduction. The cases of decoding and
    lifts are written here, and generation is used in its raw form,
    whose type is equal or convertible to the given one.

    The file is D3's MLTTUniverses.TypingProperties.SubjectReduction,
    with the cases of booleans, sums and their codes added.

    System: MLTTTarget. Layer: syntactic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.DeclarativeTyping, MLTTTarget.DeclarativeInstances,
    MLTTTarget.DeclarativeInduction,
    MLTTTarget.TypingProperties.DeclarativeProperties,
    MLTTTarget.TypingProperties.DeclarativeBoundaries,
    MLTTTarget.TypingProperties.WeakDeclarativeInstance,
    MLTTTarget.TypingProperties.Substitution,
    MLTTTarget.TypingProperties.Boundary,
    MLTTTarget.TypingProperties.TypeConstructors.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll DeclarativeTyping
  DeclarativeInstances DeclarativeInduction.
From Loquat.MLTTTarget.TypingProperties Require Import DeclarativeProperties
  DeclarativeBoundaries WeakDeclarativeInstance Substitution Boundary
  TypeConstructors.

Import DeclarativeTypingData WeakDeclarativeTypingProperties.

(** ** Generation up to conversion *)

(** The type given by generation is equal or convertible to the given
    one; a well-formed one is convertible to it. *)
Lemma gen_conv_ty {Γ A A'} :
  [Γ |- A'] -> (A' = A) + [Γ |- A' ≅ A] -> [Γ |- A' ≅ A].
Proof. intros h [->|c]; [now constructor|exact c]. Qed.

Lemma gen_conv_tm {Γ A A' t u} :
  (A' = A) + [Γ |- A' ≅ A] -> [Γ |- t ≅ u : A'] -> [Γ |- t ≅ u : A].
Proof. intros [->|c] h; [exact h|exact (TermConv h c)]. Qed.

Lemma gen_univ {Γ l l'} : (U l = U l') + [Γ |- U l ≅ U l'] -> l = l'.
Proof. intros [e|c]; [now injection e|exact (univ_ty_inj c)]. Qed.

(** ** One step *)

Theorem subject_reduction_one {Γ A t t'} :
  [Γ |- t : A] -> [t ⤳ t'] -> inhabited ([Γ |- t ≅ t' : A]).
Proof.
  intros Hty Hred; induction Hred in A, Hty |- *.
  all: destruct (_termGen _ _ _ Hty) as [T [gd eA]]; cbn in gd.
  all: try solve [destruct gd].
  - (* β *)
    destruct gd as (A1 & B & [-> hf ha]).
    destruct (_termGen _ _ _ hf) as [T [(B0 & [-> hA ht]) eT]].
    destruct (boundary_tm ht) as [hB0].
    pose proof (gen_conv_ty (wfTypeProd hA hB0) eT) as c.
    destruct (prod_ty_inj c) as [[cA cB]].
    constructor; eapply gen_conv_tm; [exact eA|].
    eapply TermConv; [eapply TermBRed; [exact hA|exact ht|]|].
    + eapply wfTermConv; [exact ha|exact cA].
    + now eapply typing_subst1.
  - destruct gd as (A1 & B & [-> hf ha]).
    destruct (IHHred _ hf) as [h].
    constructor; eapply gen_conv_tm; [exact eA|].
    eapply TermAppCong; [exact h|now eapply TermRefl].
  - destruct gd as [-> hP hhz hhs hn].
    destruct (IHHred _ hn) as [h].
    constructor; eapply gen_conv_tm; [exact eA|].
    eapply TermNatElimCong;
      [now eapply TypeRefl|now eapply TermRefl|now eapply TermRefl|exact h].
  - destruct gd as [-> hP hhz hhs hn].
    constructor; eapply gen_conv_tm; [exact eA|].
    now eapply TermNatElimZero.
  - destruct gd as [-> hP hhz hhs hn].
    destruct (_termGen _ _ _ hn) as [T [[-> hn'] _]].
    constructor; eapply gen_conv_tm; [exact eA|].
    now eapply TermNatElimSucc.
  - destruct gd as [-> hP he].
    destruct (IHHred _ he) as [h].
    constructor; eapply gen_conv_tm; [exact eA|].
    eapply TermEmptyElimCong; [now eapply TypeRefl|exact h].
  - destruct gd as (A1 & B & [-> hp]).
    destruct (IHHred _ hp) as [h].
    constructor; eapply gen_conv_tm; [exact eA|].
    now eapply TermFstCong.
  - (* the first projection of a pair *)
    destruct gd as (A1 & B0 & [-> hp]).
    destruct (_termGen _ _ _ hp) as [T [[-> hA0 hB ha hb] eT]].
    pose proof (gen_conv_ty (wfTypeSig hA0 hB) eT) as c.
    destruct (sig_ty_inj c) as [[cA cB]].
    constructor; eapply gen_conv_tm; [exact eA|].
    eapply TermConv; [now eapply TermFstBeta|exact cA].
  - destruct gd as (A1 & B & [-> hp]).
    destruct (IHHred _ hp) as [h].
    constructor; eapply gen_conv_tm; [exact eA|].
    now eapply TermSndCong.
  - (* the second projection of a pair *)
    destruct gd as (A1 & B0 & [-> hp]).
    destruct (_termGen _ _ _ hp) as [T [[-> hA0 hB ha hb] eT]].
    pose proof (gen_conv_ty (wfTypeSig hA0 hB) eT) as c.
    destruct (sig_ty_inj c) as [[cA cB]].
    constructor; eapply gen_conv_tm; [exact eA|].
    eapply TermConv; [now eapply TermSndBeta|].
    eapply typing_subst1; [|exact cB].
    eapply wfTermFst, wfTermPair; eassumption.
  - (* J at reflexivity *)
    destruct gd as [-> hA hx hP hhr hy he].
    destruct (_termGen _ _ _ he) as [T [[-> hA' hz] eT]].
    pose proof (gen_conv_ty (wftTypeId hA' hz hz) eT) as c.
    destruct (id_ty_inj c) as [[cA czx czy]].
    assert (cA' : [Γ |- A0 ≅ A']) by now eapply TypeSym.
    assert (cxz : [Γ |- x ≅ z : A0])
      by (eapply TermConv; [eapply TermSym; exact czx|exact cA]).
    assert (czy' : [Γ |- z ≅ y : A0])
      by (eapply TermConv; [exact czy|exact cA]).
    constructor; eapply gen_conv_tm; [exact eA|].
    eapply TermIdElimRefl; tea.
    + eapply wfTermConv; [exact hz|exact cA].
    + now eapply TermTrans.
  - destruct gd as [-> hA hx hP hhr hy he].
    destruct (IHHred _ he) as [h].
    constructor; eapply gen_conv_tm; [exact eA|].
    eapply TermIdElim; tea.
    all: first [now eapply TypeRefl|now eapply TermRefl].
  - destruct gd as [-> hP hht hhf hb].
    destruct (IHHred _ hb) as [h].
    constructor; eapply gen_conv_tm; [exact eA|].
    eapply TermBoolElimCong; tea.
    all: first [now eapply TypeRefl|now eapply TermRefl].
  - destruct gd as [-> hP hht hhf hb].
    constructor; eapply gen_conv_tm; [exact eA|].
    now eapply TermBoolElimTrue.
  - destruct gd as [-> hP hht hhf hb].
    constructor; eapply gen_conv_tm; [exact eA|].
    now eapply TermBoolElimFalse.
  - destruct gd as [-> hA hB hP hhl hhr hs].
    destruct (IHHred _ hs) as [h].
    constructor; eapply gen_conv_tm; [exact eA|].
    eapply TermSumElimCong; tea.
    all: first [now eapply TypeRefl|now eapply TermRefl].
  - (* the eliminator of sums at a left injection *)
    destruct gd as [-> hA hB hP hhl hhr hs].
    destruct (_termGen _ _ _ hs) as [T [[-> hA' hB' ha] eT]].
    pose proof (gen_conv_ty (wfTypeSum hA' hB') eT) as c.
    destruct (sum_ty_inj c) as [[cA cB]].
    constructor; eapply gen_conv_tm; [exact eA|].
    eapply TermSumElimInl; tea.
    1,2: now eapply TypeSym.
    now eapply wfTermConv.
  - (* and at a right injection *)
    destruct gd as [-> hA hB hP hhl hhr hs].
    destruct (_termGen _ _ _ hs) as [T [[-> hA' hB' hb] eT]].
    pose proof (gen_conv_ty (wfTypeSum hA' hB') eT) as c.
    destruct (sum_ty_inj c) as [[cA cB]].
    constructor; eapply gen_conv_tm; [exact eA|].
    eapply TermSumElimInr; tea.
    1,2: now eapply TypeSym.
    now eapply wfTermConv.
  - destruct gd as (l & [-> ha]).
    destruct (IHHred _ ha) as [h].
    constructor; eapply gen_conv_tm; [exact eA|].
    now eapply TermcLiftCong.
  - (* lifts of codes: the code's universe is the lift's level *)
    destruct gd as (l0 & [-> ha]).
    destruct (_termGen _ _ _ ha) as [T [[-> hlt] eT]].
    rewrite <- (gen_univ eT) in eA.
    constructor; eapply gen_conv_tm; [exact eA|].
    eapply TermcLiftU; [now eapply boundary_tm_ctx|exact hlt].
  - destruct gd as (l0 & [-> ha]).
    destruct (_termGen _ _ _ ha) as [T [-> eT]].
    rewrite <- (gen_univ eT) in eA.
    constructor; eapply gen_conv_tm; [exact eA|].
    eapply TermcLiftNat; now eapply boundary_tm_ctx.
  - destruct gd as (l0 & [-> ha]).
    destruct (_termGen _ _ _ ha) as [T [-> eT]].
    rewrite <- (gen_univ eT) in eA.
    constructor; eapply gen_conv_tm; [exact eA|].
    eapply TermcLiftEmpty; now eapply boundary_tm_ctx.
  - destruct gd as (l0 & [-> ha]).
    destruct (_termGen _ _ _ ha) as [T [(l1 & [-> ha0 hb0]) eT]].
    rewrite <- (gen_univ eT) in eA.
    constructor; eapply gen_conv_tm; [exact eA|].
    now eapply TermcLiftProd.
  - destruct gd as (l0 & [-> ha]).
    destruct (_termGen _ _ _ ha) as [T [(l1 & [-> ha0 hb0]) eT]].
    rewrite <- (gen_univ eT) in eA.
    constructor; eapply gen_conv_tm; [exact eA|].
    now eapply TermcLiftSig.
  - destruct gd as (l0 & [-> ha]).
    destruct (_termGen _ _ _ ha) as [T [(l1 & [-> ha0 hx hy]) eT]].
    rewrite <- (gen_univ eT) in eA.
    constructor; eapply gen_conv_tm; [exact eA|].
    now eapply TermcLiftId.
  - destruct gd as (l0 & [-> ha]).
    destruct (_termGen _ _ _ ha) as [T [-> eT]].
    rewrite <- (gen_univ eT) in eA.
    constructor; eapply gen_conv_tm; [exact eA|].
    eapply TermcLiftUnit; now eapply boundary_tm_ctx.
  - destruct gd as (l0 & [-> ha]).
    destruct (_termGen _ _ _ ha) as [T [-> eT]].
    rewrite <- (gen_univ eT) in eA.
    constructor; eapply gen_conv_tm; [exact eA|].
    eapply TermcLiftBool; now eapply boundary_tm_ctx.
  - destruct gd as (l0 & [-> ha]).
    destruct (_termGen _ _ _ ha) as [T [(l1 & [-> ha0 hb0]) eT]].
    rewrite <- (gen_univ eT) in eA.
    constructor; eapply gen_conv_tm; [exact eA|].
    now eapply TermcLiftSum.
Qed.

(** Types reduce only by decoding, whose argument is a code. *)
Theorem subject_reduction_one_type {Γ A A'} :
  [Γ |- A] -> [A ⤳ A'] -> inhabited ([Γ |- A ≅ A']).
Proof.
  intros Hty Hred.
  destruct Hred.
  all: inversion Hty; subst; clear Hty; refold.
  all: match goal with h : [_ |- _ : U _] |- _ => rename h into ha end.
  - destruct (subject_reduction_one ha Hred) as [h].
    constructor; now eapply TypeElCong.
  - destruct (_termGen _ _ _ ha) as [T [[-> hlt] _]].
    constructor; eapply TypeElU; [now eapply boundary_tm_ctx|exact hlt].
  - constructor; eapply TypeElNat; now eapply boundary_tm_ctx.
  - constructor; eapply TypeElEmpty; now eapply boundary_tm_ctx.
  - destruct (_termGen _ _ _ ha) as [T [(l1 & [-> ha0 hb]) _]].
    constructor; now eapply TypeElProd.
  - destruct (_termGen _ _ _ ha) as [T [(l1 & [-> ha0 hb]) _]].
    constructor; now eapply TypeElSig.
  - destruct (_termGen _ _ _ ha) as [T [(l1 & [-> ha0 hx hy]) _]].
    constructor; now eapply TypeElId.
  - constructor; eapply TypeElUnit; now eapply boundary_tm_ctx.
  - constructor; eapply TypeElBool; now eapply boundary_tm_ctx.
  - destruct (_termGen _ _ _ ha) as [T [(l1 & [-> ha0 hb]) _]].
    constructor; now eapply TypeElSum.
  - destruct (_termGen _ _ _ ha) as [T [(l1 & [-> ha0]) _]].
    constructor; now eapply TypeElLift.
Qed.

(** ** Many steps *)

(** A well-typed term typed-reduces to every term it reduces to, and a
    well-formed type to every type it reduces to. *)
Theorem subject_reduction {Γ t t' A} :
  [Γ |- t : A] -> [t ⤳* t'] -> inhabited ([Γ |- t ⤳* t' : A]).
Proof.
  intros Hty Hr.
  enough (h : inhabited ([Γ |- t ≅ t' : A]))
    by (destruct h as [h]; constructor; now constructor).
  induction Hr in Hty |- *.
  - constructor; now eapply TermRefl.
  - destruct (subject_reduction_one Hty o) as [h1].
    destruct (boundary_tm_conv_r h1) as [ht].
    destruct (IHHr ht) as [h2].
    constructor; now eapply TermTrans.
Qed.

Theorem subject_reduction_type {Γ A A'} :
  [Γ |- A] -> [A ⤳* A'] -> inhabited ([Γ |- A ⤳* A']).
Proof.
  intros Hty Hr.
  enough (h : inhabited ([Γ |- A ≅ A']))
    by (destruct h as [h]; constructor; now constructor).
  induction Hr in Hty |- *.
  - constructor; now eapply TypeRefl.
  - destruct (subject_reduction_one_type Hty o) as [h1].
    destruct (boundary_ty_conv_r h1) as [hA].
    destruct (IHHr hA) as [h2].
    constructor; now eapply TypeTrans.
Qed.

(** The reduct of a well-typed term is well-typed, and so is the reduct
    of a well-formed type. *)
Corollary subject_reduction_raw {Γ t t' A} :
  [Γ |- t : A] -> [t ⤳* t'] -> inhabited ([Γ |- t' : A]).
Proof.
  intros Hty Hr; destruct (subject_reduction Hty Hr) as [[_ _ h]].
  exact (boundary_tm_conv_r h).
Qed.

Corollary subject_reduction_raw_ty {Γ A A'} :
  [Γ |- A] -> [A ⤳* A'] -> inhabited ([Γ |- A']).
Proof.
  intros Hty Hr; destruct (subject_reduction_type Hty Hr) as [[_ _ h]].
  exact (boundary_ty_conv_r h).
Qed.

(** For example, the decoding of the code of natural numbers. *)
Example subject_reduction_el_nat {Γ l} :
  [|- Γ] -> inhabited ([Γ |- tEl (cNat l) ⤳* tNat]).
Proof.
  intros wfΓ; eapply subject_reduction_type.
  - eapply wfTypeEl; now eapply wfTermcNat.
  - eapply redSuccAlg; [exact elNat|exact redIdAlg].
Qed.
