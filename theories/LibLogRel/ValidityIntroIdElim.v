(** Validity of J, for the systems built from LogRel-Coq that have Σ
    and identity types, generic over the terms (IdElimValid). The
    systems' J differ in their computation rule, not here: J's
    substitution law and its congruence in the logical relation, each
    system's idElimCongRed, are hypotheses, the latter at any proof
    that refl is reducible (IdElimCongRedStmt), since each system
    restates the library's reflCongRed.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Id.v at commit 9ca549d, its lemma
    IdElimValid. Moved here from the copies of
    Validity/Introductions/IdElim.v in MLTTSigmaId and
    MLTTSigmaId_WeakJ, with the terms made a parameter and the term
    formers found by instance resolution; IdElimValid, a headline
    theorem, is restated in the rows, and up_twice_subst and
    idElimMotive_Idsubst_eq, which the rows proved by AutoSubst, are
    proved by the substitution laws and read by the rows' J.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import TermFormers TermFormerLaws
  JudgmentNotations GenericProperties TypingBaseProperties
  ConvTypeBaseProperties ConvTermBaseProperties ConvNeuBaseProperties
  RedTypeProperties RedTermBaseProperties SigIdTypingProperties
  SigIdConvTermProperties SigIdConvNeuProperties SigIdRedTermProperties
  SigIdTypeProperties GenericDeterminism LogRelDef LogRelWhRedTy
  LogRelEscape LogRelInversion LogRelTransitivityConsequences WhRenLaws
  ValidityDef ValidityInduction ValidityProperties ValidityIrrelevance
  LogRelIntroId LogRelPrelude ValidityIrrelevancePER ValidityIntroId.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws
  PiLaws SigIdLaws BaseFormerLaws WellWeakening WellWeakeningLemmas
  SubstLemmas.
From Equations Require Import Equations.

Import UnscopedNotations.

Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section IdElimValidity.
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
      (Snd := Snd) (Id := Id) (Refl := Refl) (IdElim := IdElim)}
    {BLaws : BaseFormerLaws (U := U) (Nat := Nat) (Zero := Zero) (Succ := Succ)
      (Empty := Empty)}
    `{!WhRenLaws isType isPosType whnf whne}
    {subst_fun : (nat -> term) -> term -> term}
    {up_ren_fun : (nat -> nat) -> nat -> nat}
    {up_subst_fun : (nat -> term) -> nat -> term}
    {FLaws : SubstFunctionLaws term subst_fun up_ren_fun up_subst_fun}
    {EqDecT : EqDec term}.

  #[local] Existing Instance perLRTy.
  #[local] Existing Instance perLRTm.
  #[local] Existing Instance ValidityIrrelevancePER.perValid.
  #[local] Existing Instance ValidityIrrelevancePER.perSubst.
  #[local] Existing Instance ValidityIrrelevancePER.perValidTy.
  #[local] Existing Instance ValidityIrrelevancePER.iperValidTy.
  #[local] Existing Instance ValidityIrrelevancePER.perValidTm.
  #[local] Existing Instance ValidityTactics.packed_valid_tyPER.
  #[local] Existing Instance ValidityTactics.iperValidTm.
  #[local] Existing Instance ValidityTactics.packed_valid_tmPER.

  Local Notation subst_scons2 :=
    (SubstLemmas.subst_scons2 subst_fun up_ren_fun up_subst_fun).
  Local Notation subst_upup_scons2 :=
    (SubstLemmas.subst_upup_scons2 subst_fun up_ren_fun up_subst_fun).
  Local Notation shift_up_eq :=
    (SubstLemmas.shift_up_eq subst_fun up_ren_fun up_subst_fun).
  Local Definition Id_subst' := Id_subst (SigIdLaws := SILaws).
  Local Definition Rel_subst' := Rel_subst (PiLaws := PLaws).
  Local Definition Refl_subst' := Refl_subst (SigIdLaws := SILaws).

  Hypothesis IdElim_subst : forall A x P hr y e (σ : nat -> term),
    (IdElim A x P hr y e)[σ] =
      IdElim A[σ] x[σ] P[up_subst_fun (up_subst_fun σ)] hr[σ] y[σ] e[σ].

  (** The congruence of J in the relation, at any proof that refl is
      reducible: each system's idElimCongRed, which names its own. *)
  Definition IdElimCongRedStmt := forall Γ l A A' x x' P P' hr hr' y y' e e'
    (RA : [Γ ||-<l> A ≅ A'])
    (Rxx' : [RA | _ ||- x ≅ x' : _])
    (RIAxx : [Γ ||-<l> Id A x x ≅ Id A' x' x'])
    (RP0 : [Γ ,, A ,, Id A⟨@wk1 _ _ _ Γ A⟩ x⟨@wk1 _ _ _ Γ A⟩ (Rel 0) |- P])
    (RP0' : [Γ ,, A' ,, Id A'⟨@wk1 _ _ _ Γ A'⟩ x'⟨@wk1 _ _ _ Γ A'⟩ (Rel 0) |- P'])
    (RPP0 : [Γ ,, A ,, Id A⟨@wk1 _ _ _ Γ A⟩ x⟨@wk1 _ _ _ Γ A⟩ (Rel 0) |- P ≅ P'])
    (RP : forall {y y' e e'}
      (Ryy' : [RA | _ ||- y ≅ y' : _])
      {RIAxy : [Γ ||-<l> Id A x y ≅ Id A' x' y']}
      (Ree' : [ RIAxy | _ ||- e ≅ e' : _]),
      [Γ ||-<l> P[e .: y..] ≅ P'[e' .: y'..]])
    (Rrfl : [RIAxx | _ ||- Refl A x ≅ Refl A' x' : _])
    (Rhrhr' : [RP Rxx' Rrfl | _ ||- hr ≅ hr' : _])
    (Ryy' : [RA | _ ||- y ≅ y' : _])
    (RIAxy : [Γ ||-<l> Id A x y ≅ Id A' x' y'])
    (Ree' : [RIAxy | _ ||- e ≅ e' : _]),
    [RP Ryy' Ree' | _ ||- IdElim A x P hr y e ≅ IdElim A' x' P' hr' y' e' : _].

  Hypothesis idElimCongRed : IdElimCongRedStmt.

  (** The substitutions of J's motive, which the rows proved by
      AutoSubst. *)
  Lemma up_twice_subst t a b σ :
    t[up_subst_fun (up_subst_fun σ)][a[σ] .: b[σ]..] = t[a .: b..][σ].
  Proof. now rewrite subst_upup_scons2, subst_scons2. Qed.

  Lemma idElimMotive_Idsubst_eq {Γ Δ A x σ} :
    Id A[σ]⟨@wk1 _ _ _ Δ A[σ]⟩ x[σ]⟨@wk1 _ _ _ Δ A[σ]⟩ (Rel 0) =
      (Id A⟨@wk1 _ _ _ Γ A⟩ x⟨@wk1 _ _ _ Γ A⟩ (Rel 0))[up_subst_fun σ].
  Proof.
    rewrite Id_subst', !wk1_ren_on, !shift_up_eq, Rel_subst',
      (up_subst_fun_eq (up_subst_fun := up_subst_fun)), (Rel_ids (PLaws := PLaws)).
    reflexivity.
  Qed.

  Lemma IdElimValid {Γ Γ' l A A' x x' P P' hr hr' y y' e e'}
    (VΓ : [||-v Γ ≅ Γ'])
    (VA : [_ ||-v<l> A ≅ A' | VΓ ])
    (Vx : [_ ||-v<l> x ≅ x' : _ | _ | VA])
    (VΓext : idElimMotiveCtxEqStmt Γ Γ' A A' x x')
    (VP : [_ ||-v<l> P ≅ P' | VΓext])
    (VIdxx := (IdValid VΓ VA Vx Vx))
    (VPhr := substIdElimMotive VΓ VA Vx VΓext VP Vx VIdxx (reflValid VΓ VA Vx _))
    (Vhr : [_ ||-v<l> hr ≅ hr' : _ | _ | VPhr ])
    (Vy : [_ ||-v<l> y ≅ y' : _ | _ | VA])
    (VId : [Γ ||-v<l> Id A x y ≅ Id A' x' y' | VΓ])
    (Ve : [_ ||-v<l> e ≅ e' : _ | _ | VId])
    (VPye := substIdElimMotive VΓ VA Vx VΓext VP Vy VId Ve) :
    [_ ||-v<l> IdElim A x P hr y e ≅ IdElim A' x' P' hr' y' e' : _ | _ | VPye].
  Proof.
    constructor; intros; cbn; rewrite !IdElim_subst.
    instValid Vσσ'.
    pose proof (Vuu0 := liftSubst' (idElimMotiveCtxIdValid VΓ VA Vx) (liftSubst' VA Vσσ')).
    set (wfΔ' := wfc_cons _ _) in Vuu0.
    epose proof (Vuu := irrelevanceSubst _ VΓext _ wfΔ' Vuu0).
    instValid Vuu.
    pose proof RVIdxx as RIxx; rewrite !Id_subst' in RIxx.
    pose proof RVId as RIxy; rewrite !Id_subst' in RIxy.
    eapply irrLREq; [now rewrite <-up_twice_subst|].
    unshelve eapply (idElimCongRed _ _ _ _ _ _ _ _ _ _ _ _ _ _ RVA RVx RIxx _ _ _ _ (reflCongRed RVA RVx RIxx) _ RVy RIxy
      (irrLREq RVId RIxy (Id_subst' _ _ _ _) RVe)).
    - erewrite idElimMotive_Idsubst_eq; now eapply escape.
    - erewrite idElimMotive_Idsubst_eq.
      pose (t := idElimMotiveCtxIdValid _ (symValidTy' VA) (symValidTm' Vx)).
      pose proof (Vuu1 := liftSubst' t (liftSubst' (symValidTy' VA) (symSubst _ _ _ wfΔ Vσσ'))).
      set (wfΔ'' := wfc_cons _ _) in Vuu1.
      now unshelve eapply (escape (validTyExt (symValidTy' VP) _ (irrelevanceSubst _ _ _ _ Vuu1))).
    - erewrite idElimMotive_Idsubst_eq; now eapply escapeEq.
    - intros * Ry ? Re.
      epose proof (Vext := idElimMotiveScons2Red Vx VΓext Vσσ' Ry Re).
      instValid Vext; now rewrite 2!subst_upup_scons2.
    - eapply irrLREq; [|exact RVhr].
      now rewrite <-up_twice_subst, Refl_subst'.
  Qed.

End IdElimValidity.

