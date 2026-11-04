(** Reflection for the logical relation of the systems built from
    LogRel-Coq that have Σ and identity types, one type former at a
    time, generic over the terms: well-typed neutral terms related by
    neutral conversion are reducibly equal at the universe, at neutral
    types, and at Π and Σ types.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Neutral.v at commit 9ca549d, to the end of
    section ReflectSig; the rest of that file is in
    LibLogRel.LogRelNeutral. Moved here from the copies of
    LogicalRelation/NeutralLemmas.v in MLTTSigmaId and
    MLTTSigmaId_WeakJ, with the terms made a parameter, the term formers
    found by instance resolution (LibLogRel.TermFormers), and the
    renaming of Π and Σ types taken from the classes PiLaws and
    SigIdLaws.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel.Utils, LibLogRel.Tactics, LibLogRel.TermFormers,
    LibLogRel.TermFormerLaws, LibLogRel.JudgmentNotations,
    LibLogRel.GenericJudgments, LibLogRel.GenericProperties, the property
    classes of LibLogRel.TypingBaseProperties,
    LibLogRel.ConvTypeBaseProperties, LibLogRel.ConvTermBaseProperties,
    LibLogRel.ConvNeuBaseProperties, LibLogRel.RedTypeProperties,
    LibLogRel.RedTermBaseProperties, LibLogRel.SigIdTypeProperties,
    LibLogRel.SigIdTypingProperties, LibLogRel.SigIdConvTermProperties,
    LibLogRel.SigIdConvNeuProperties and LibLogRel.SigIdRedTermProperties,
    LibLogRel.SigIdGenericConsequences, LibLogRel.SigIdGenericDerived,
    LibLogRel.SigIdGenericEta, LibLogRel.GenericDeterminism,
    LibLogRel.NotationsLogRel, LibLogRel.LogRelPrelude, .LogRelUniverse,
    .LogRelNe, .LogRelPoly, .LogRelPi, .LogRelNat, .LogRelEmpty, .LogRelSig,
    .LogRelId, .LogRelDef, .LogRelHelper, .LogRelHelperId, .LogRelInduction,
    LibLogRel.LogRelWhRedTy, LibLogRel.LogRelWhRedTyHelper,
    LibLogRel.LogRelWhRedTm, LibLogRel.LogRelWhRedTmHelper,
    LibLogRel.LogRelEscape, LibLogRel.LogRelInversion, LibLogRel.LogRelFold,
    LibLogRel.LogRelIrrelevanceSigId, LibLogRel.LogRelIrrelevance,
    LibLogRel.LogRelSymmetry, LibLogRel.LogRelTransitivityLemmas,
    LibLogRel.LogRelTransitivityLemmasSigId, LibLogRel.LogRelTransitivity,
    LibLogRel.LogRelTransitivityConsequences, LibLogRel.PackedPER,
    LibLogRel.Syntax.RenamingLaws, LibLogRel.Syntax.SubstitutionLaws,
    LibLogRel.Syntax.RawWeakening, LibLogRel.Syntax.ContextAccess,
    LibLogRel.Syntax.WellWeakening,
    LibLogRel.Syntax.WellWeakeningLemmas,
    LibLogRel.Syntax.WeakeningSubstLemmas, LibLogRel.Syntax.PiLaws,
    LibLogRel.Syntax.SigIdLaws, LibLogRel.AutoSubst, Equations, Stdlib.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Stdlib Require Import CRelationClasses.
(** Loaded for the rewriting schemes of eq that they declare, which
    subst would otherwise declare inside the polymorphic section below,
    where it cannot. *)
From Stdlib Require EqdepFacts.
From Equations.Prop Require EqDecInstances.
From Loquat.LibLogRel Require Import Utils Tactics TermFormers TermFormerLaws
  JudgmentNotations GenericJudgments GenericProperties TypingBaseProperties
  ConvTypeBaseProperties ConvTermBaseProperties ConvNeuBaseProperties
  RedTypeProperties RedTermBaseProperties SigIdTypingProperties
  SigIdConvTermProperties SigIdConvNeuProperties SigIdRedTermProperties
  SigIdTypeProperties SigIdGenericConsequences SigIdGenericDerived
  SigIdGenericEta GenericDeterminism NotationsLogRel LogRelPrelude LogRelUniverse LogRelNe
  LogRelPoly LogRelPi LogRelNat LogRelEmpty LogRelSig LogRelId LogRelDef
  LogRelHelper LogRelHelperId LogRelInduction LogRelWhRedTy
  LogRelWhRedTyHelper LogRelWhRedTm LogRelWhRedTmHelper LogRelEscape
  LogRelInversion LogRelFold LogRelIrrelevanceSigId LogRelIrrelevance
  LogRelSymmetry LogRelTransitivityLemmas
  LogRelTransitivityLemmasSigId LogRelTransitivity
  LogRelTransitivityConsequences PackedPER.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws RawWeakening
  ContextAccess WellWeakening WellWeakeningLemmas WeakeningSubstLemmas PiLaws
  SigIdLaws.

Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Set Universe Polymorphism.
Set Printing Universes.
Set Printing Primitive Projection Parameters.
Set Primitive Projections.
From Equations Require Import Equations.

Section NeutralLemmas.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {SLaws : SubstitutionLaws term}
    {isPosType whnf whne : term -> Type}
    {red : term -> term -> Set} {elimSuccHypTy : term -> term}
    `{U : HasU term} `{isType : HasIsType term} `{Rel : HasRel term}
    `{Prod : HasProd term} `{Lam : HasLam term} `{App : HasApp term}
    `{Nat : HasNat term} `{Zero : HasZero term} `{Succ : HasSucc term}
    `{NatElim : HasNatElim term} `{Empty : HasEmpty term}
    `{EmptyElim : HasEmptyElim term}
    `{Sig : HasSig term} `{Pair : HasPair term} `{Fst : HasFst term}
    `{Snd : HasSnd term} `{Id : HasId term} `{Refl : HasRefl term}
    `{IdElim : HasIdElim term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}
    `{!WhTypeLaws isType isPosType whne}
    `{!WhRedLaws isType whnf whne red}
    `{!WhTermLaws whnf}
    `{!WfContextProperties (term := term) (ta := ta)}
    `{!WfTypeBaseProperties (term := term) (ta := ta)}
    `{!WfTypeUnivProperties (term := term) (U := U) (ta := ta)}
    `{!TypingBaseProperties (term := term) (ta := ta)}
    `{!ConvTypeBaseProperties (term := term) (ta := ta)}
    `{!ConvTypeUnivProperties (term := term) (U := U) (ta := ta)}
    `{!ConvTermBaseProperties (term := term) (ta := ta)}
    `{!ConvNeuBaseProperties (term := term) (whne := whne) (ta := ta)}
    `{!RedTypeProperties (term := term) (red := red) (ta := ta)}
    `{!RedTypeTermProperties (term := term) (U := U) (ta := ta)}
    `{!RedTermBaseProperties (term := term) (red := red) (ta := ta)}
    `{!WfTypeProperties (term := term) (ta := ta)}
    `{!ConvTypeProperties (term := term) (ta := ta)}
    `{!TypingProperties (term := term) (elimSuccHypTy := elimSuccHypTy)
      (ta := ta)}
    `{!TypingUnivProperties (term := term) (U := U) (ta := ta)}
    `{!ConvTermProperties (term := term) (isPosType := isPosType) (ta := ta)}
    `{!ConvTermUnivProperties (term := term) (U := U) (ta := ta)}
    `{!RedTermProperties (term := term) (elimSuccHypTy := elimSuccHypTy)
      (ta := ta)}
    `{!ConvNeuProperties (term := term) (elimSuccHypTy := elimSuccHypTy)
      (ta := ta)}
    `{!TypeHeadLaws isType whne}
    `{!TermFormerLaws whne}
    {PLaws : PiLaws (Rel := Rel) (Prod := Prod) (Lam := Lam) (App := App)}
    {SILaws : SigIdLaws (Rel := Rel) (Sig := Sig) (Pair := Pair) (Fst := Fst)
      (Snd := Snd) (Id := Id) (Refl := Refl) (IdElim := IdElim)}.

  #[local] Existing Instance perLRTy.
  #[local] Existing Instance perLRTm.

  Definition neu {l Γ} {A B : term} :
    [Γ |- A] -> [Γ |- B] -> [ Γ |- A ~ B : U] -> [Γ ||-<l> A ≅ B].
  Proof.
    intros; apply LRne_.
    exists A B ; tea; now eapply redtywf_refl.
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Lemma neU {l l' Γ A B n n'} (h : URedTy (term := term) (U := U) l Γ A B) :
    [Γ |- n : A] ->
    [Γ |- n ~ n' : A] ->  URedTm (term := term) (U := U) (isType := isType) l' Γ n.
  Proof.
    assert [Γ |- A ≅ U] by exact (whredL_conv (LRU_ (l:=l) h)).
    intros; exists n.
    * eapply redtmwf_conv; tea; now eapply redtmwf_refl.
    * now eapply isType_whne, convneu_whne.
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Definition reflect {l Γ A B} (RA : [Γ ||-<l> A ≅ B]) :=
   forall n n',
      [Γ |- n : A] ->
      [Γ |- n' : A] ->
      [Γ |- n ~ n' : A] ->
      [Γ ||-<l> n ≅ n' : _ | RA].


  Lemma reflect_diag {l Γ A B} (RA : [Γ ||-<l> A ≅ B]) (c : reflect RA) :
    forall n, [Γ |- n : A] -> [Γ |- n ~ n : A] -> [Γ ||-<l> n : A | RA].
  Proof.
    intros; eapply c.
    all: eassumption.
  Qed.

  Lemma reflect_var0 {l Γ A A' B'} (RA : [Γ ,, A ||-<l> A' ≅ B']) :
    reflect RA ->
    [Γ ,, A |- A⟨↑⟩ ≅ A'] ->
    [Γ |- A] ->
    [Γ ,, A ||-<l> Rel 0 : A' | RA].
  Proof.
    intros cRA conv HA.
    assert [Γ ,, A |- Rel 0 : A'].
    1:{
      eapply ty_conv; tea; escape.
      now eapply ty_var0.
    }
    eapply reflect_diag; tea.
    eapply convneu_var; tea.
  Qed.


  Lemma reflect_U {l Γ A B} (h : URedTy (term := term) (U := U) l Γ A B) : reflect (LRU_ h).
  Proof.
    assert [Γ |- A ≅ U] by exact (whredL_conv (LRU_ (l:=l) h)).
    intros n n' tyn tyn' conv.
    cbn; exists (neU h tyn conv) (neU h tyn' (symmetry conv)).
    * cbn; eapply convtm_convneu; [exact isPosType_U|]; now eapply convneu_conv.
    * eapply redTyRecBwd, neu.
      1,2: now eapply wft_term, ty_conv.
      now eapply convneu_conv.
  Qed.


  Lemma reflect_ne {l Γ A B} (RA : neRedTy Γ A B) : reflect (LRne_ l RA).
  Proof.
    intros ? **. pose proof (h := whredL_conv (LRne_ l RA)); cbn in h.
    exists n n'; cbn.
    1,2: eapply redtmwf_refl; now eapply ty_conv.
    now eapply convneu_conv.
  Qed.


  Section ReflectPi.
  Context {l Γ A B} (RA : [Γ ||-Π< l > A ≅ B]).

  Let convΠ : [Γ |- A ≅ outTyL RA] := whredL_conv (LRPi' RA).

  #[local]
  Definition funred {n} : [Γ |- n : A] -> [Γ |- n ~ n : A] -> PiRedTm (Lam := Lam) RA n.
  Proof.
    intros. exists n; cbn.
    - now eapply redtmwf_refl, ty_conv.
    - constructor; now eapply convneu_conv.
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Lemma reflect_Pi
    (ihdom : forall (Δ : list term) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ]),
          reflect (PolyRed.shpRed RA ρ h))
    (ihcod : forall (Δ : list term) (a b : term) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ])
            (ha : [PolyRed.shpRed RA ρ h | Δ ||- a ≅ b: _]),
          reflect (PolyRed.posRed RA ρ h ha))
    : reflect (LRPi' RA).
  Proof.
    destruct (ParamRedTy.redL RA).
    intros ???? h.
    pose proof (lrefl h); pose proof (urefl h).
    unshelve econstructor.
    1,2: now apply funred.
    * cbn; eapply convtm_eta ; tea.
      1-4: first [now eapply ty_conv| constructor; now eapply convneu_conv].
      rewrite <-(var0_wk1_id (Γ := Γ) (A := RA.(ParamRedTy.domL))
        (t := RA.(ParamRedTy.codL))), <-Rel_ids.
      assert [Γ,, ParamRedTy.domL RA |-[ ta ] Rel 0 : (ParamRedTy.domL RA)⟨@wk1 _ _ _ Γ (ParamRedTy.domL RA)⟩]
      by (rewrite wk1_ren_on; eapply ty_var0; now destruct RA as [???? []]).
      unshelve eapply escapeTm, ihcod.
      2: gtyping.
      2: eapply reflect_var0; [eapply ihdom| | eassumption].
      all: erewrite <-!wk1_ren_on.
      2,3: now eapply ty_app_ren.
      1: apply convty_wk; [gtyping| destruct RA; now eapply lrefl].
      eapply convneu_app_ren; tea.
      eapply escapeTm, ihdom; tea; now apply convneu_var.
      Unshelve. gtyping.
    * cbn; intros; apply ihcod; cbn.
      + escape; now eapply ty_app_ren.
      + eapply ty_conv.
        1: escape; now eapply ty_app_ren.
        pose proof (kripkeLRlrefl (PolyRed.posRed RA) _ _ hab).
        escape; now symmetry.
      + eapply convneu_app_ren.
        1,2: eassumption.
        now escape.
  Qed.

  End ReflectPi.

  Section ReflectSig.
  Context {l Γ A B} (RA : [Γ ||-Σ< l > A ≅ B]).

  Let convΣ : [Γ |- A ≅ outTyL RA] := whredL_conv (LRSig' RA).

  #[local]
  Definition sigred {n} : [Γ |- n : A] -> [Γ |- n ~ n : A] -> SigRedTm (Pair := Pair) RA n.
  Proof.
    intros. exists n; cbn.
    - now eapply redtmwf_refl, ty_conv.
    - constructor; now eapply convneu_conv.
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  #[local]
  Definition hconv_fst
    (ihdom : forall (Δ : list term) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ]),
          reflect (PolyRed.shpRed RA ρ h))
    {n n' Δ} (ρ : Δ ≤ Γ) (h : [ |- Δ])  :
    [Γ |- n : A] -> [Γ |- n' : A] -> [Γ |- n ~ n' : A] ->
    [PolyRed.shpRed RA ρ h | Δ ||- Fst n⟨ρ⟩ ≅ Fst n'⟨ρ⟩ : _].
  Proof.
    intros; eapply ihdom; rewrite !wk_fst.
    1,2: eapply ty_wk; tea; now eapply ty_fst, ty_conv.
    eapply convneu_wk; tea; now eapply convneu_fst, convneu_conv.
  Qed.

  #[local]
  Definition hconv_snd
    (ihdom : forall (Δ : list term) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ]),
          reflect (PolyRed.shpRed RA ρ h))
    (ihcod : forall (Δ : list term) (a b : term) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ])
            (ha : [PolyRed.shpRed RA ρ h | Δ ||- a ≅ b: _]),
          reflect (PolyRed.posRed RA ρ h ha))
    {n n' Δ} (ρ : Δ ≤ Γ) (h : [ |- Δ])
    (tyn : [Γ |- n : A]) (tyn' : [Γ |- n' : A]) (convnn' : [Γ |- n ~ n' : A])
    (hfst := hconv_fst ihdom ρ h tyn tyn' convnn') :
    [PolyRed.posRed RA ρ h hfst | Δ ||- Snd n⟨ρ⟩ ≅ Snd n'⟨ρ⟩ : _].
  Proof.
    intros; eapply ihcod; rewrite !wk_fst, !wk_snd, <-subst_ren_subst_mixed.
    1,2: eapply ty_wk; tea.
    * now eapply ty_snd, ty_conv.
    * eapply ty_conv.
      1: now eapply ty_snd, ty_conv.
      assert (wfΓ : [|-Γ]) by gtyping.
      pose (hfst' := hconv_fst ihdom wk_id wfΓ tyn tyn' convnn').
      pose proof (kr := kripkeLRlrefl (PolyRed.posRed RA) wk_id wfΓ hfst').
      rewrite 2!wk_fst,<-2!eq_subst_scons in kr; escape; now symmetry.
    * eapply convneu_wk; tea; now eapply convneu_snd, convneu_conv.
  Qed.

  Lemma reflect_Sig
    (ihdom : forall (Δ : list term) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ]),
          reflect (PolyRed.shpRed RA ρ h))
    (ihcod : forall (Δ : list term) (a b : term) (ρ : Δ ≤ Γ) (h : [ |-[ ta ] Δ])
            (ha : [PolyRed.shpRed RA ρ h | Δ ||- a ≅ b: _]),
          reflect (PolyRed.posRed RA ρ h ha))
    : reflect (LRSig' RA).
  Proof.
    destruct (ParamRedTy.redL RA).
    intros ???? h.
    pose proof (lrefl h); pose proof (urefl h).
    unshelve econstructor.
    1,2: now apply sigred.
    * intros; now eapply hconv_fst.
    * assert (wfΓ : [|-Γ]) by gtyping.
      unshelve epose proof (hfst := hconv_fst ihdom wk_id wfΓ _ _ h); tea.
      unshelve epose proof (hsnd := hconv_snd ihdom ihcod wk_id wfΓ _ _ h); tea.
      cbn in hsnd; escape.
      rewrite !wk_fst,<-?eq_subst_scons,!wk_id_ren_on in *.
      eapply (convtm_eta_sig (term := term) (Sig := Sig)) ; cbn in * ; tea.
      all: first [now eapply ty_conv| constructor; now eapply convneu_conv].
    * intros; now eapply hconv_snd.
  Qed.
  End ReflectSig.

End NeutralLemmas.
