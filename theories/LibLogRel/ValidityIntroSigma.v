(** Validity of the rules for Σ types: the type former and its
    congruence, at a type level and in the universe, and the
    projections, for the systems built from LogRel-Coq that have Σ and
    identity types, generic over the terms.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/Validity/Introductions/Sigma.v at commit 9ca549d, up to
    section ProjRed. Moved here from the copies of
    Validity/Introductions/Sigma.v in MLTTSigmaId and MLTTSigmaId_WeakJ,
    with the terms made a parameter and the term formers found by
    instance resolution, the lifting of substitutions the systems' own,
    through SubstFunctionLaws, and the substitution of the projections
    and of the universe by SigIdLaws and BaseFormerLaws where the rows
    computed, so that SigRedU relates its terms at U[σ]; SigValidU,
    fstValid and sndValid, headline theorems, are restated in the rows.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils Tactics TermFormers TermFormerLaws
  JudgmentNotations GenericProperties TypingBaseProperties
  ConvTypeBaseProperties ConvTermBaseProperties ConvNeuBaseProperties
  RedTypeProperties RedTermBaseProperties SigIdTypingProperties
  SigIdConvTermProperties SigIdConvNeuProperties SigIdRedTermProperties
  SigIdTypeProperties GenericDeterminism LogRelUniverse LogRelDef
  LogRelHelper LogRelWhRedTy
  LogRelWhRedTmHelper LogRelEscape
  LogRelInversion LogRelFold LogRelIrrelevance
  LogRelTransitivityConsequences WhRenLaws ValidityDef
  ValidityInduction ValidityProperties ValidityEscape LogRelInstKripke LogRelNormalRed
  LogRelIntroSigma ValidityTactics ValidityIntroUniverse ValidityIntroPoly.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws
  WellWeakening PiLaws SigIdLaws BaseFormerLaws.
From Equations Require Import Equations.

Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Set Universe Polymorphism.
Set Printing Primitive Projection Parameters.

Section SigmaValidity.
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
      functions, and the laws of the projections and of the universe
      with their classes given, so that rewriting finds them. *)
  Local Notation subst_sig :=
    (SigIdLaws.subst_sig subst_fun up_ren_fun up_subst_fun).
  Local Notation eta_up_single_subst :=
    (SubstLemmas.eta_up_single_subst subst_fun up_ren_fun up_subst_fun).
  Local Notation singleSubstComm' :=
    (SubstLemmas.singleSubstComm' subst_fun up_ren_fun up_subst_fun).
  Local Definition Fst_subst' := Fst_subst (SigIdLaws := SILaws).
  Local Definition Snd_subst' := Snd_subst (SigIdLaws := SILaws).
  Local Definition U_subst' := U_subst (BaseFormerLaws := BLaws).


Lemma validΣdom {Γ Γ' F F' G G' l}
  {VΓ : [||-v Γ ≅ Γ']}
  (VΣ : [Γ ||-v<l> Sig F G ≅ Sig F' G' | VΓ]) :
  [Γ ||-v<l> F ≅ F' | VΓ].
Proof.
  constructor; intros ? wfΔ ?? Vσ.
  pose proof (RΣ := validTyExt VΣ wfΔ Vσ).
  rewrite 2!subst_sig in RΣ; exact (redΣdom RΣ).
Qed.

Lemma validΣcod {Γ Γ' F F' G G' l}
  {VΓ : [||-v Γ ≅ Γ']}
  (VΣ : [Γ ||-v<l> Sig F G ≅ Sig F' G' | VΓ]) :
  [Γ,, F ||-v<l> G ≅ G' | validSnoc VΓ (validΣdom VΣ)].
Proof.
  constructor; intros ? wfΔ ?? [Vσ hd].
  pose proof (RΠ := validTyExt VΣ wfΔ Vσ).
  rewrite 2!subst_sig in RΠ.
  generalize (instKripkeSubst (normRedΣ RΠ).(PolyRed.posRed) _ hd).
  cbn -[wk1]; now rewrite 2!eta_up_single_subst.
Qed.

Lemma SigRed {Γ Γ' F G F' G' l}
  (VΓ : [||-v Γ ≅ Γ'])
  (VF : [ Γ ||-v< l > F ≅ F' | VΓ ])
  (VG : [ Γ ,, F ||-v< l > G ≅ G' | validSnoc VΓ VF ])
  {Δ σ σ'} (wfΔ : [ |-[ ta ] Δ]) (Vσ : [VΓ | Δ ||-v σ ≅ σ' : _ | wfΔ])
  : [ Δ ||-< l > (Sig F G)[σ] ≅ (Sig F' G')[σ'] ].
Proof.
  rewrite 2!subst_sig; eapply LRSig', substParamRedTy; tea; intros.
  - now eapply wft_sig.
  - now eapply convty_sig.
Qed.

Lemma SigValid {Γ Γ' F G F' G' l}
  (VΓ : [||-v Γ ≅ Γ'])
  (VF : [ Γ ||-v< l > F ≅ F' | VΓ ])
  (VG : [ Γ ,, F ||-v< l > G ≅ G' | validSnoc VΓ VF ])
  : [Γ ||-v< l > Sig F G ≅ Sig F' G' | VΓ].
Proof. constructor; intros; now eapply SigRed. Qed.


Section SigTmValidity.

  Section Lemmas.
  Context {Γ Γ' F  F' G  G'} {VΓ : [||-v Γ ≅ Γ']}
    {VF : [ Γ ||-v< one > F ≅ F' | VΓ ]}
    (VU : [ Γ ,, F ||-v< one > U | validSnoc VΓ VF ])
    (VFeqU : [ Γ ||-v< one > F ≅ F' : U | VΓ | UValid VΓ ])
    (VGeqU : [ Γ ,, F ||-v< one > G ≅ G' : U | validSnoc VΓ VF | VU ]).


  Lemma SigURedTm {Δ σ σ'} (tΔ : [ |-[ ta ] Δ]) (Vσ : [VΓ | Δ ||-v σ ≅ σ' : _ | tΔ])
    : URedTm.URedTm (term := term) (U := U) (isType := isType) zero Δ (Sig F G)[σ].
  Proof.
    exists (Sig F G)[σ].
    2: rewrite subst_sig; apply isType_Sig.
    pose proof (Vuσσ := liftSubst' VF Vσ); instValid Vσ ; instValid Vuσσ; escape;
      eapply redtmwf_refl; rewrite subst_sig; eapply ty_sig.
    - rewrite <- (U_subst' σ); eassumption.
    - rewrite <- (U_subst' (up_subst_fun σ)); eassumption.
  Defined. (* data: a witness in Type; matches and projections on it reduce *)
  End Lemmas.

  Context {Γ Γ' F  F' G  G'} {VΓ : [||-v Γ ≅ Γ']}
    {VF : [ Γ ||-v< one > F ≅ F' | VΓ ]}
    {VU : [ Γ ,, F ||-v< one > U | validSnoc VΓ VF ]}
    (VFU : [ Γ ||-v< one > F ≅ F' : U | VΓ | UValid VΓ ])
    (VGU : [ Γ ,, F ||-v< one > G ≅ G' : U | validSnoc VΓ VF | VU ]).

  Lemma SigRedU {Δ σ σ'} (tΔ : [ |-[ ta ] Δ]) (Vσ : [VΓ | Δ ||-v σ ≅ σ' : _ | tΔ])
    : [ Δ ||-< one > (Sig F G)[σ] ≅ (Sig F' G')[σ'] : U[σ] | validTyExt (UValid VΓ) tΔ Vσ ].
  Proof.
    set (RΣ := SigURedTm VU VFU VGU tΔ Vσ).
    pose (v := validSnoc VΓ (urefl VF)).
    unshelve epose (RΣ' := @SigURedTm _ _ F' F' G' G' _ _ _ _ _ _ _ _ _ (urefl Vσ)).
    1-4: ltac2:(Control.enter irrValid).
    unshelve eexists RΣ RΣ'.
    - cbn; instValid Vσ; instValid (liftSubst' VF Vσ); escape.
      rewrite 2!subst_sig; eapply convtm_sig.
      + rewrite <- (U_subst' σ); eassumption.
      + rewrite <- (U_subst' σ); eassumption.
      + rewrite <- (U_subst' (up_subst_fun σ)); eassumption.
    - unshelve (eapply redTyRecBwd, cumLR, SigRed; tea).
      all: unshelve (eapply univValid; tea; irrValid).
      eapply UValid.
  Qed.

  Lemma SigValidU : [ Γ ||-v< one > Sig F G ≅ Sig F' G' : U | VΓ | UValid VΓ ].
  Proof. econstructor; intros Δ tΔ  σ σ' Vσσ'; eapply SigRedU. Qed.

End SigTmValidity.


Section ProjRed.

  Context {l Γ Γ' F F' G G' } (VΓ : [||-v Γ ≅ Γ'])
    (VF : [Γ ||-v< l > F ≅ F' | VΓ ])
    (VG : [Γ ,, F ||-v< l > G ≅ G' | validSnoc VΓ VF])
    (VΣ := SigValid VΓ VF VG).

  Lemma fstValid {p p'} (Vp : [Γ ||-v<l> p ≅ p' : _ | VΓ | VΣ]):
    [Γ ||-v<l> Fst p ≅ Fst p' : _ | VΓ | VF].
  Proof.
    constructor; intros; cbn; instValid Vσσ'; rewrite 2!Fst_subst'.
    pose proof RVΣ as RΣ; rewrite 2!subst_sig in RΣ.
    pose proof (irrLREq _ RΣ (subst_sig _ _ _) RVp) as RVp'.
    eapply (fstRed RΣ RVF); eapply irrLR; exact RVp'.
  Qed.

  Lemma sndValid {p p'} (Vp : [Γ ||-v<l> p ≅ p' : _ | VΓ | VΣ])
    (VGfst := substS VG (fstValid Vp)) :
    [Γ ||-v<l> Snd p ≅ Snd p' : _ | VΓ | VGfst].
  Proof.
    constructor; intros; cbn; instValid Vσσ'; rewrite 2!Snd_subst'.
    pose proof RVΣ as RΣ; rewrite 2!subst_sig in RΣ.
    pose proof (irrLREq _ RΣ (subst_sig _ _ _) RVp) as RVp'.
    unshelve (eapply irrLREq; [|eapply (sndRed RΣ); eapply irrLR; exact RVp']).
    + now rewrite <-2!Fst_subst', <-2!singleSubstComm'.
    + now rewrite <-Fst_subst', singleSubstComm'.
  Qed.

End ProjRed.

End SigmaValidity.
