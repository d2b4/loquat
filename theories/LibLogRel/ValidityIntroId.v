(** Validity of the rules for identity types, for the systems built
    from LogRel-Coq that have Σ and identity types, generic over the
    terms: the type former and its congruence, at a type level and in
    the universe, refl, and the lemmas on the motive of J.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Id.v at commit 9ca549d, up to
    idElimMotiveScons2Red. Moved here from the copies of
    Validity/Introductions/Id.v in MLTTSigmaId and MLTTSigmaId_WeakJ,
    with the terms made a parameter and the term formers found by
    instance resolution, the lifting of substitutions the systems' own,
    through SubstFunctionLaws, and the substitutions that the rows
    simplified by AutoSubst rewritten by the laws; IdValidU and
    reflValid, headline theorems, are restated in the rows.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Tactics TermFormers TermFormerLaws
  JudgmentNotations GenericProperties TypingBaseProperties
  ConvTypeBaseProperties ConvTermBaseProperties ConvNeuBaseProperties
  RedTypeProperties RedTermBaseProperties SigIdTypingProperties
  SigIdConvTermProperties SigIdConvNeuProperties SigIdRedTermProperties
  SigIdTypeProperties GenericDeterminism LogRelDef LogRelWhRedTy
  LogRelWhRedTmHelper LogRelEscape LogRelInversion
  LogRelTransitivityConsequences WhRenLaws ValidityDef ValidityInduction
  ValidityProperties ValidityIrrelevance LogRelIntroId ValidityTactics
  ValidityIntroUniverse ValidityIntroVar LogRelUniverse LogRelPrelude
  LogRelIrrelevance.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws
  PiLaws SigIdLaws BaseFormerLaws WellWeakening WellWeakeningLemmas
  WeakeningSubstLemmas.
From Equations Require Import Equations.

Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section IdValidity.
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

  (** The substitution lemmas of LibLogRel.Syntax at the systems'
      functions, so that rewriting finds them. *)
  Local Notation subst_scons2 :=
    (SubstLemmas.subst_scons2 subst_fun up_ren_fun up_subst_fun).
  Local Definition Id_subst' := Id_subst (SigIdLaws := SILaws).
  Local Definition Refl_subst' := Refl_subst (SigIdLaws := SILaws).
  Local Definition U_subst' := U_subst (BaseFormerLaws := BLaws).
  Local Definition Rel_subst' := Rel_subst (PiLaws := PLaws).

  Lemma IdValid {Γ Γ' l A A' x x' y y'}
    (VΓ : [||-v Γ ≅ Γ'])
    (VA : [_ ||-v<l> A ≅ A' | VΓ])
    (Vx : [_ ||-v<l> x ≅ x' : _ | _ | VA])
    (Vy : [_ ||-v<l> y ≅ y' : _ | _ | VA]) :
    [_ ||-v<l> Id A x y ≅ Id A' x' y' | VΓ].
  Proof.
    constructor; intros; rewrite 2!Id_subst'; instValid vσσ'; now eapply (IdRed (Id := Id)).
  Qed.

  Lemma IdValidU {Γ Γ' l} {A A' x x' y y' : term}
    (VΓ : [||-v Γ ≅ Γ'])
    (VU := UValid VΓ)
    (VAU : [_ ||-v<one> A ≅ A' : (U : term) | VΓ | VU])
    (VA := univValid l VAU)
    (Vx : [_ ||-v<l> x ≅ x' : _ | _ | VA])
    (Vy : [_ ||-v<l> y ≅ y' : _ | _ | VA]) :
    [_ ||-v<one> Id A x y ≅ Id A' x' y' : _ | VΓ | VU].
  Proof.
    constructor; intros; rewrite 2!Id_subst'; instValid Vσσ'.
    pose proof RVU as RU; rewrite 2!U_subst' in RU.
    apply (irrLREq RU RVU (eq_sym (U_subst' _))).
    unshelve eapply (IdCongRedU (Id := Id) RU); refold.
    all: first [exact (irrLREq RVU RU (U_subst' _) RVAU) | now eapply univValid
      | now eapply (irrLREqCum _ _ eq_refl)].
  Qed.

  Lemma reflValid {Γ Γ' l A A' B x x'}
    (VΓ : [||-v Γ ≅ Γ'])
    (VA : [_ ||-v<l> A ≅ A' | VΓ ])
    (Vx : [_ ||-v<l> x ≅ x' : _ | _ | VA])
    (VId : [_ ||-v<l> Id A x x ≅ B | VΓ]) :
    [_ ||-v<l> Refl A x ≅ Refl A' x' : _ | _ | VId].
  Proof.
    constructor; intros; rewrite 2!Refl_subst'; instValid Vσσ'; escape.
    pose proof RVId as RId; rewrite Id_subst' in RId.
    apply (irrLREq RId RVId (eq_sym (Id_subst' _ _ _ _))).
    now eapply (reflCongRed0 (Id := Id) (Refl := Refl)).
  Qed.


  Lemma idElimMotiveCtxIdValid {Γ Γ' l A A' x x'}
    (VΓ : [||-v Γ ≅ Γ' ])
    (VA : [_ ||-v<l> A ≅ A' | VΓ])
    (Vx : [_ ||-v<l> x ≅ x' : _ | _ | VA]) :
    [Γ,, A ||-v< l > Id A⟨@wk1 _ _ _ Γ A⟩ x⟨@wk1 _ _ _ Γ A⟩ (Rel 0) ≅ Id A'⟨@wk1 _ _ _ Γ' A'⟩ x'⟨@wk1 _ _ _ Γ' A'⟩ (Rel 0) | validSnoc VΓ VA].
  Proof.
    unshelve eapply IdValid.
    3: eapply var0Valid.
    erewrite wk1_irr; now eapply wk1ValidTm.
  Qed.


  (** The type of J's motive's last variable, substituted. *)
  Lemma idElimMotive_Id_scons {Γ} (A x y : term) σ :
    (Id A⟨@wk1 _ _ _ Γ A⟩ x⟨@wk1 _ _ _ Γ A⟩ (Rel 0))[y .: σ] = Id A[σ] x[σ] y.
  Proof. rewrite Id_subst', !wk1_subst, Rel_subst'; reflexivity. Qed.

  Definition idElimMotiveCtxEqStmt Γ Γ' A A' x x' :=
    [||-v (Γ,, A ,, Id A⟨@wk1 _ _ _ Γ A⟩ x⟨@wk1 _ _ _ Γ A⟩ (Rel 0)) ≅ (Γ',, A' ,, Id A'⟨@wk1 _ _ _ Γ' A'⟩ x'⟨@wk1 _ _ _ Γ' A'⟩ (Rel 0))].

  Lemma idElimMotiveCtxEq {Γ Γ' l A A' x x'}
    (VΓ : [||-v Γ ≅ Γ'])
    (VA : [_ ||-v<l> A ≅ A' | VΓ ])
    (Vxx' : [_ ||-v<l> x ≅ x' : _ | _ | VA]) :
    idElimMotiveCtxEqStmt Γ Γ' A A' x x'.
  Proof.
    now eapply validSnoc, idElimMotiveCtxIdValid.
  Defined. (* data: a witness in Type; matches and projections on it reduce *)


  Lemma idElimMotiveScons2Valid {Γ Γ' l A A' x x' y y' e e'}
    (VΓ : [||-v Γ ≅ Γ'])
    (VA : [_ ||-v<l> A ≅ A' | VΓ])
    (Vx : [_ ||-v<l> x ≅ x' : _ | _ | VA])
    (Vy : [Γ ||-v<l> y ≅ y' : _ | _ | VA])
    (VId : [Γ ||-v<l> Id A x y ≅ Id A' x' y' | VΓ])
    (Ve : [_ ||-v<l> e ≅ e' : _ | _ | VId])
    (VΓext : idElimMotiveCtxEqStmt Γ Γ' A A' x x')
    Δ (wfΔ: [ |-[ ta ] Δ]) {σ σ'} (Vσσ': [VΓ | Δ ||-v σ ≅ σ' : _ | wfΔ]) :
      [VΓext | Δ ||-v (e[σ] .: (y[σ] .: σ)) ≅ (e'[σ'] .: (y'[σ'] .: σ')) : _ | wfΔ].
  Proof.
    epose (Vσy := consValidSubst Vσσ' Vy).
    unshelve epose (consSubst _ _ Vσy (idElimMotiveCtxIdValid VΓ VA Vx) _).
    4: now eapply irrelevanceSubst.
    instValid Vσσ'; eapply irrLREq; tea; now rewrite Id_subst', idElimMotive_Id_scons.
  Qed.

  Lemma substIdElimMotive {Γ Γ' l A A' x x' P P' y y' e e'}
    (VΓ : [||-v Γ ≅ Γ'])
    (VA : [_ ||-v<l> A ≅ A' | VΓ])
    (Vx : [_ ||-v<l> x ≅ x' : _ | _ | VA])
    (VΓext : idElimMotiveCtxEqStmt Γ Γ' A A' x x')
    (VP : [_ ||-v<l> P ≅ P' | VΓext])
    (Vy : [Γ ||-v<l> y ≅ y' : _ | _ | VA])
    (VId : [Γ ||-v<l> Id A x y ≅ Id A' x' y' | VΓ])
    (Ve : [_ ||-v<l> e ≅ e' : _ | _ | VId]) :
    [_ ||-v<l> P[e .: y ..] ≅ P'[e' .: y' ..] | VΓ].
  Proof.
    constructor; intros.
    rewrite 2!subst_scons2; eapply validTyExt; tea.
    now eapply idElimMotiveScons2Valid.
  Qed.

  Lemma idElimMotiveScons2Red {Γ Γ' l A A' x x' y y' e e'}
    {VΓ : [||-v Γ ≅ Γ']}
    {VA : [_ ||-v<l> A ≅ A' | VΓ]}
    (Vx : [_ ||-v<l> x ≅ x' : _ | _ | VA])
    (VΓext : idElimMotiveCtxEqStmt Γ Γ' A A' x x')
    {Δ} {wfΔ : [|-Δ]}
    {σ σ'} (Vσσ' : [_ ||-v σ ≅ σ' : _ | VΓ | wfΔ])
    {RVA : [Δ ||-<l> A[σ] ≅ A'[σ']]}
    (Ry : [RVA | Δ ||- y ≅ y' : _])
    {RId : [Δ ||-<l> Id A[σ] x[σ] y ≅ Id A'[σ'] x'[σ'] y']}
    (Re : [RId | Δ ||- e ≅ e' : _]) :
      [VΓext | Δ ||-v (e .: (y .: σ)) ≅ (e' .: (y' .: σ')) : _ | wfΔ].
  Proof.
    pose proof (invValiditySnoc VΓext) as (?&VΓA& VIdA &->).
    pose proof (invValiditySnoc VΓA) as (?&?& ? &->).
    unshelve eapply consSubst.
    1: unshelve eapply consSubst; [now eapply irrelevanceSubst|now eapply irrLR].
    eapply irrLREqCum; tea; now rewrite idElimMotive_Id_scons.
  Qed.

End IdValidity.
