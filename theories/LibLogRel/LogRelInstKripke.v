(** Instantiation of the Kripke-style quantifications of the logical
    relation of the systems built from LogRel-Coq that have Σ and
    identity types, generic over the terms: at the identity weakening,
    at the last variable, and at a reducible argument.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), files
    theories/LogicalRelation/Definition/Helper.v (instKripke) and
    theories/LogicalRelation/InstKripke.v at commit 9ca549d. Moved here
    from the copies of LogicalRelation/Definition/Helper.v (instKripke)
    and LogicalRelation/InstKripke.v in MLTTSigmaId and
    MLTTSigmaId_WeakJ, with the terms made a parameter, the term formers
    found by instance resolution (LibLogRel.TermFormers), and the
    substitutions written with the variables ids of Autosubst, which the
    rows' tRel unfolds to.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel.LogRelNeutralLemmas, LibLogRel.LogRelNeutral, LibLogRel.Utils, LibLogRel.Tactics, LibLogRel.TermFormers,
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

From Loquat.LibLogRel Require Import LogRelNeutralLemmas LogRelNeutral.

Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Set Universe Polymorphism.
Set Printing Universes.
Set Printing Primitive Projection Parameters.
Set Primitive Projections.
From Equations Require Import Equations.

Section InstKripke.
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

  Lemma instKripke {Γ A B l} (wfΓ : [|-Γ])
    (h : forall Δ (ρ : Δ ≤ Γ) (wfΔ : [|-Δ]), [Δ ||-<l> A⟨ρ⟩ ≅ B⟨ρ⟩]) :
    [Γ ||-<l> A ≅ B].
  Proof.
    specialize (h Γ wk_id wfΓ); now rewrite 2!wk_id_ren_on in h.
  Qed.

  Lemma instKripkeTm {Γ A A' t u l} (wfΓ : [|-Γ])
    {h : forall Δ (ρ : Δ ≤ Γ) (wfΔ : [|-Δ]), [Δ ||-<l> A⟨ρ⟩ ≅ A'⟨ρ⟩]}
    (eq : forall Δ (ρ : Δ ≤ Γ) (wfΔ : [|-Δ]), [h Δ ρ wfΔ | Δ ||- t⟨ρ⟩ ≅ u⟨ρ⟩ : _])
    : [instKripke wfΓ h | Γ ||- t ≅ u : _].
  Proof.
    specialize (eq Γ wk_id wfΓ); rewrite !wk_id_ren_on in eq.
    eapply irrLREq; tea; now rewrite wk_id_ren_on.
  Qed.

  Lemma instKripkeFam {Γ A A' B B' l} (wfΓ : [|-Γ])
    {hA : forall Δ (ρ : Δ ≤ Γ) (wfΔ : [|-Δ]), [Δ ||-<l> A⟨ρ⟩ ≅ A'⟨ρ⟩]}
    (hB : forall Δ a b (ρ : Δ ≤ Γ) (wfΔ : [|-Δ])
      (hab : [hA Δ ρ wfΔ | Δ ||- a ≅ b : _]),
      [Δ ||-<l> B[a .: ρ >> ids] ≅ B'[b .: ρ >> ids]])
    : [ Γ ,, A ||-<l> B ≅ B'].
  Proof.
    pose proof (instKripke wfΓ hA).
    escape. assert (wfΓA : [|- Γ ,, A]) by now eapply wfc_cons.
    unshelve epose proof (hinst := hB (Γ ,, A) (ids 0) (ids 0) (@wk1 _ _ _ Γ A) wfΓA _).
    1: rewrite <-Rel_ids; eapply var0; tea; now rewrite wk1_ren_on.
    now rewrite 2!var0_wk1_id in hinst.
  Qed.

  Lemma instKripkeFamTm {Γ A A' B B' t u l} (wfΓ : [|-Γ])
    {hA : forall Δ (ρ : Δ ≤ Γ) (wfΔ : [|-Δ]), [Δ ||-<l> A⟨ρ⟩ ≅ A'⟨ρ⟩]}
    {hB : forall Δ a b (ρ : Δ ≤ Γ) (wfΔ : [|-Δ])
      (hab : [hA Δ ρ wfΔ | Δ ||- a ≅ b : _]),
      [Δ ||-<l> B[a .: ρ >> ids] ≅ B'[b .: ρ >> ids]]}
    (eq : forall Δ a b (ρ : Δ ≤ Γ) (wfΔ : [|-Δ])
      (hab : [hA Δ ρ wfΔ | Δ ||- a ≅ b : _]),
      [hB Δ a b ρ wfΔ hab | Δ ||- t[a .: ρ >> ids] ≅ u[b .: ρ >> ids] : _])
    : [ instKripkeFam wfΓ hB |  Γ ,, A ||- t ≅ u : _].
  Proof.
    pose proof (instKripke wfΓ hA).
    escape. assert (wfΓA : [|- Γ ,, A]) by now eapply wfc_cons.
    unshelve epose proof (hinst := eq (Γ ,, A) (ids 0) (ids 0) (@wk1 _ _ _ Γ A) wfΓA _).
    1: rewrite <-Rel_ids; eapply var0; tea; now rewrite wk1_ren_on.
    rewrite 2!var0_wk1_id in hinst.
    eapply irrLREq; tea; now rewrite var0_wk1_id.
  Qed.

  Lemma instKripkeFamConv {Γ A A' B B' l} (wfΓ : [|-Γ])
    {hA : forall Δ (ρ : Δ ≤ Γ) (wfΔ : [|-Δ]), [Δ ||-<l> A⟨ρ⟩ ≅ A'⟨ρ⟩]}
    (hB : forall Δ a b (ρ : Δ ≤ Γ) (wfΔ : [|-Δ])
      (hab : [hA Δ ρ wfΔ | Δ ||- a ≅ b : _]),
      [Δ ||-<l> B[a .: ρ >> ids] ≅ B'[b .: ρ >> ids]])
    : [ Γ ,, A' ||-<l> B ≅ B'].
  Proof.
    unshelve eapply instKripkeFam.
    2: intros; symmetry; eauto.
    1: tea.
    unshelve (intros; eapply hB; now eapply irrLRSym); tea.
  Qed.


  Lemma instKripkeFamConvTm {Γ A A' B B' t u l} (wfΓ : [|-Γ])
    {hA : forall Δ (ρ : Δ ≤ Γ) (wfΔ : [|-Δ]), [Δ ||-<l> A⟨ρ⟩ ≅ A'⟨ρ⟩]}
    {hB : forall Δ a b (ρ : Δ ≤ Γ) (wfΔ : [|-Δ])
      (hab : [hA Δ ρ wfΔ | Δ ||- a ≅ b : _]),
      [Δ ||-<l> B[a .: ρ >> ids] ≅ B'[b .: ρ >> ids]]}
    (eq : forall Δ a b (ρ : Δ ≤ Γ) (wfΔ : [|-Δ])
      (hab : [hA Δ ρ wfΔ | Δ ||- a ≅ b : _]),
      [hB Δ a b ρ wfΔ hab | Δ ||- t[a .: ρ >> ids] ≅ u[b .: ρ >> ids] : _])
    : [ instKripkeFamConv wfΓ hB |  Γ ,, A' ||- t ≅ u : _].
  Proof.
    eapply irrLR.
    unshelve eapply instKripkeFamTm.
    2: tea.
    2: intros; symmetry; eauto.
    1: unshelve (intros; eapply hB; now eapply irrLRSym); tea.
    intros; unshelve eapply irrLR, eq; tea; now eapply irrLRSym.
  Qed.

  Lemma instKripkeSubst {Γ A A' B B' l}
    {hA : forall Δ (ρ : Δ ≤ Γ) (wfΔ : [|-Δ]), [Δ ||-<l> A⟨ρ⟩ ≅ A'⟨ρ⟩]}
    (hB : forall Δ a b (ρ : Δ ≤ Γ) (wfΔ : [|-Δ])
      (hab : [hA Δ ρ wfΔ | Δ ||- a ≅ b : _]),
      [Δ ||-<l> B[a .: ρ >> ids] ≅ B'[b .: ρ >> ids]])
    (RA : [Γ ||-<l> A ≅ A'])
    [t t']
    (ht : [_ ||-<l> t ≅ t' : _ | RA])
    : [ Γ ||-<l> B[t..] ≅ B'[t'..]].
  Proof.
    erewrite 2!eq_subst_scons; unshelve eapply hB.
    2:rewrite 2! wk_id_ren_on; eapply irrLREq; tea; now rewrite wk_id_ren_on.
    escape; gtyping.
  Qed.

  Lemma instKripkeSubstTm {Γ A A' B B' u u' l}
    {hA : forall Δ (ρ : Δ ≤ Γ) (wfΔ : [|-Δ]), [Δ ||-<l> A⟨ρ⟩ ≅ A'⟨ρ⟩]}
    {hB : forall Δ a b (ρ : Δ ≤ Γ) (wfΔ : [|-Δ])
      (hab : [hA Δ ρ wfΔ | Δ ||- a ≅ b : _]),
      [Δ ||-<l> B[a .: ρ >> ids] ≅ B'[b .: ρ >> ids]]}
    (eq : forall Δ a b (ρ : Δ ≤ Γ) (wfΔ : [|-Δ])
      (hab : [hA Δ ρ wfΔ | Δ ||- a ≅ b : _]),
      [hB Δ a b ρ wfΔ hab | Δ ||- u[a .: ρ >> ids] ≅ u'[b .: ρ >> ids] : _])
    (RA : [Γ ||-<l> A ≅ A'])
    [t t' ]
    (ht : [_ ||-<l> t ≅ t' : _ | RA])
    : [ _ ||-<l> u[t..] ≅ u'[t'..] : _ | instKripkeSubst hB RA ht].
  Proof.
    erewrite 2!eq_subst_scons; eapply irrLREq.
    2: unshelve eapply eq.
    1: now rewrite <-eq_subst_scons.
    2: rewrite 2!wk_id_ren_on; eapply irrLREq; tea; now rewrite wk_id_ren_on.
    escape; gtyping.
  Qed.

End InstKripke.
