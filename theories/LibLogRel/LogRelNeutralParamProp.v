(** Reflection of neutrals at the Π and Σ cases of the Prop-valued
    logical relations of D3 and D5, given reflection at their domains
    and codomains, generic over the terms and over the relation: a
    neutral function is related to a convertible one when its
    applications are, η making the two convertible, and a neutral pair
    when its projections are. The relation's symmetry, transitivity,
    its term relations being partial equivalences, and its escape
    lemmas are hypotheses, which each system proves of its own
    relation; whether a neutral is a lift is a parameter.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Neutral.v at commit 9ca549d: funred,
    reflect_Pi, sigred, hconv_fst, hconv_snd and reflect_Sig, the
    conversion of the codomain at two related arguments coming from
    symmetry and transitivity of the relation. Moved here from the
    copies of D3's LogicalRelation/NeutralParam.v in MLTTUniverses and
    MLTTTarget, with the terms and the relation made parameters.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import TermFormers JudgmentNotations GenericJudgments
  GenericProperties TypingBaseProperties ConvTypeBaseProperties ConvTermBaseProperties
  ConvNeuBaseProperties RedTypeProperties RedTermBaseProperties SigIdTypingProperties
  SigIdConvTermProperties SigIdConvNeuProperties SigIdRedTermProperties SigIdTypeProperties
  SigIdGenericConsequences SigIdGenericDerived SigIdGenericEta LogRelPiProp LogRelSigProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws RawWeakening
  WellWeakening WellWeakeningLemmas WeakeningSubstLemmas PiLaws SigIdLaws.
Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Section NeutralParamProp.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {Laws : RenamingLaws term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {SLaws : SubstitutionLaws term}
    {isPosType whne : term -> Type}
    {red : term -> term -> Set} {elimSuccHypTy : term -> term}
    `{U : HasU term} `{Rel : HasRel term}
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
    {PLaws : PiLaws (Rel := Rel) (Prod := Prod) (Lam := Lam) (App := App)}
    {SILaws : SigIdLaws (Rel := Rel) (Sig := Sig) (Pair := Pair) (Fst := Fst)
      (Snd := Snd) (Id := Id) (Refl := Refl) (IdElim := IdElim)}.

  (** The relation, at a level, between two types in a context, with
      its term relation, and the test for a lift. *)
  Variable LogRel : nat -> list term -> term -> term -> (term -> term -> Prop) -> Prop.
  Variable isLift : term -> bool.

  Hypothesis LogRel_sym : forall {l Γ A B R},
    LogRel l Γ A B R -> LogRel l Γ B A (fun t u => R u t).
  Hypothesis LogRel_trans : forall {l l' Γ A B C R R'},
    LogRel l Γ A B R -> LogRel l' Γ B C R' ->
    LogRel l Γ A C R /\ (forall t u v, R t u -> R' u v -> R t v).
  Hypothesis LogRel_PER : forall {l Γ A R}, LogRel l Γ A A R -> RelationClasses.PER R.
  Hypothesis isLift_Rel : forall n, isLift (Rel n) = false.
  Hypothesis isLift_App : forall f a, isLift (App f a) = false.
  Hypothesis isLift_Fst : forall p, isLift (Fst p) = false.
  Hypothesis isLift_Snd : forall p, isLift (Snd p) = false.
  Hypothesis escape : forall {l Γ A B R}, LogRel l Γ A B R -> inhabited (TypeConvWf Γ A B).
  Hypothesis escapeTm : forall {l Γ A B R t u},
    LogRel l Γ A B R -> R t u -> inhabited (TermConvWf Γ A t u).

  Local Notation PiRedTmEq := (PiRedTmEq (Lam := Lam) (App := App)).
  Local Notation SigRedTmEq := (SigRedTmEq (Pair := Pair) (Fst := Fst) (Snd := Snd)).

  (** [R] reflects the neutrals of [A] that are not lifts. *)
  Definition Reflects (Γ : list term) (A : term) (R : term -> term -> Prop) : Prop :=
    forall n n', isLift n = false -> isLift n' = false ->
      [Γ |- n : A] -> [Γ |- n' : A] -> [Γ |- n ~ n' : A] -> R n n'.

Section Param.

  Variables (l : nat) (T : term -> term -> term) (Γ : list term) (A B : term)
    (P : ParamRedTy T Γ A B) (RA : DomRel Γ) (RB : CodRel Γ).

  Hypothesis hdom : forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
    LogRel l Δ (domL P)⟨ρ⟩ (domR P)⟨ρ⟩ (RA Δ ρ).
  Hypothesis hcod : forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RA Δ ρ a b ->
    LogRel l Δ (codL P)[a .: (ρ >> ids)] (codR P)[b .: (ρ >> ids)]
      (RB Δ ρ a b).

  (** The codomain at two related arguments: both are related to the
      codomain on the right at the second, so to each other. *)
  Lemma cod_conv_args {Δ a b} (ρ : Δ ≤ Γ) (wfΔ : [|- Δ]) :
    RA Δ ρ a b ->
    inhabited ([Δ |- (codL P)[b .: (ρ >> ids)] ≅ (codL P)[a .: (ρ >> ids)]]).
  Proof.
    intros hab.
    pose proof (hd := hdom Δ ρ wfΔ).
    pose proof (LogRel_PER (proj1 (LogRel_trans hd (LogRel_sym hd)))) as hPER.
    assert (hbb : RA Δ ρ b b) by (etransitivity; [symmetry|]; exact hab).
    pose proof (h1 := hcod Δ a b ρ wfΔ hab).
    pose proof (h2 := hcod Δ b b ρ wfΔ hbb).
    destruct (escape (proj1 (LogRel_trans h2 (LogRel_sym h1)))) as [[_ _ hc]].
    constructor; exact hc.
  Qed.

  Lemma conv_outTy : [Γ |- A ≅ T (domL P) (codL P)].
  Proof.
    eapply convty_wfexp; [exact (redL _ _ _ _ P)|apply redtywf_refl|].
    - exact (tyr_wf_r (redL _ _ _ _ P)).
    - etransitivity; [exact (eq _ _ _ _ P)|symmetry; exact (eq _ _ _ _ P)].
  Qed.

  Lemma wf_ctx : [|- Γ].
  Proof. exact (wfc_wft (domTyL _ _ _ _ P)). Qed.

  Lemma subst_wk_id (Q a : term) : Q[a .: (wk_id (Γ := Γ)) >> ids] = Q[a..].
  Proof. apply subst_ext; intros [|n]; [reflexivity|]; cbn; now rewrite ?wk_to_ren_id. Qed.

  Lemma subst1_wk {Δ} (ρ : Δ ≤ Γ) (Q a : term) :
    Q[a..]⟨ρ⟩ = Q[a⟨ρ⟩ .: (ρ >> ids)].
  Proof. exact (subst_ren_subst_mixed ρ). Qed.

End Param.

Section ReflectPi.

  Variables (l : nat) (Γ : list term) (A B : term)
    (ΠA : ParamRedTy Prod Γ A B) (RA : DomRel Γ) (RB : CodRel Γ).

  Hypothesis hdom : forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
    LogRel l Δ (domL ΠA)⟨ρ⟩ (domR ΠA)⟨ρ⟩ (RA Δ ρ).
  Hypothesis hcod : forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RA Δ ρ a b ->
    LogRel l Δ (codL ΠA)[a .: (ρ >> ids)] (codR ΠA)[b .: (ρ >> ids)]
      (RB Δ ρ a b).
  Hypothesis ihdom : forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
    Reflects Δ (domL ΠA)⟨ρ⟩ (RA Δ ρ).
  Hypothesis ihcod : forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RA Δ ρ a b ->
    Reflects Δ (codL ΠA)[a .: (ρ >> ids)] (RB Δ ρ a b).

  Lemma PiRedTmEq_reflect : Reflects Γ A (PiRedTmEq ΠA RA RB).
  Proof.
    intros n n' _ _ tyn tyn' h.
    pose proof (conv_outTy _ _ _ _ ΠA) as hA.
    pose proof (ty_conv tyn hA) as hn; pose proof (ty_conv tyn' hA) as hn'.
    pose proof (convneu_conv h hA) as hc.
    assert (hnn : [Γ |- n ~ n : Prod (domL ΠA) (codL ΠA)])
      by (etransitivity; [exact hc|symmetry; exact hc]).
    assert (hnn' : [Γ |- n' ~ n' : Prod (domL ΠA) (codL ΠA)])
      by (etransitivity; [symmetry; exact hc|exact hc]).
    pose proof (wf_ctx _ _ _ _ ΠA) as wfΓ.
    pose proof (domTyL _ _ _ _ ΠA) as hdTy.
    assert (wfΓd : [|- Γ ,, domL ΠA]) by (apply wfc_cons; assumption).
    set (ρ1 := wk1 (Γ := Γ) (domL ΠA)).
    assert (hv0 : [Γ ,, domL ΠA |- Rel 0 : (domL ΠA)⟨ρ1⟩])
      by (unfold ρ1; rewrite wk1_ren_on; exact (ty_var0 hdTy)).
    pose proof (hv := ihdom _ ρ1 wfΓd (Rel 0) (Rel 0) (isLift_Rel 0) (isLift_Rel 0) hv0 hv0
      (convneu_var hv0)).
    destruct (escapeTm (hdom _ ρ1 wfΓd) hv) as [[_ _ hv0c]].
    pose proof (happ := ihcod _ _ _ ρ1 wfΓd hv (App n⟨ρ1⟩ (Rel 0))
      (App n'⟨ρ1⟩ (Rel 0)) (isLift_App _ _) (isLift_App _ _)
      (ty_app_ren ρ1 tyn hA hv0) (ty_app_ren ρ1 tyn' hA hv0)
      (convneu_app_ren ρ1 h hA hv0c)).
    destruct (escapeTm (hcod _ _ _ ρ1 wfΓd hv) happ) as [[_ _ heta]].
    unfold ρ1 in heta.
    replace (codL ΠA)[Rel 0 .: wk1 (domL ΠA) >> ids] with (codL ΠA) in heta
      by (rewrite Rel_ids; symmetry; apply var0_wk1_id).
    rewrite 2!wk1_ren_on in heta.
    apply (Build_PiRedTmEq _ _ _ _ _ _ _ _ n n').
    all: try first [exact (redtmwf_refl hn)|exact (redtmwf_refl hn')
      |(apply NeLRFun; exact hnn)|(apply NeLRFun; exact hnn')].
    - apply (convtm_eta (Prod := Prod)); [exact hdTy|exact (codTyL _ _ _ _ ΠA)|exact hn
        |constructor; exact hnn|exact hn'|constructor; exact hnn'|exact heta].
    - intros Δ a b ρ wfΔ hab.
      destruct (escapeTm (hdom Δ ρ wfΔ) hab) as [[ha hb habc]].
      destruct (cod_conv_args _ _ _ _ _ ΠA RA RB hdom hcod ρ wfΔ hab)
        as [hcb].
      apply (ihcod Δ a b ρ wfΔ hab); [apply isLift_App|apply isLift_App| | |].
      + exact (ty_app_ren ρ tyn hA ha).
      + exact (ty_conv (ty_app_ren ρ tyn' hA hb) hcb).
      + exact (convneu_app_ren ρ h hA habc).
  Qed.

End ReflectPi.

Section ReflecSig.

  Variables (l : nat) (Γ : list term) (A B : term)
    (ΣA : ParamRedTy Sig Γ A B) (RA : DomRel Γ) (RB : CodRel Γ).

  Hypothesis hdom : forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
    LogRel l Δ (domL ΣA)⟨ρ⟩ (domR ΣA)⟨ρ⟩ (RA Δ ρ).
  Hypothesis hcod : forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RA Δ ρ a b ->
    LogRel l Δ (codL ΣA)[a .: (ρ >> ids)] (codR ΣA)[b .: (ρ >> ids)]
      (RB Δ ρ a b).
  Hypothesis ihdom : forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
    Reflects Δ (domL ΣA)⟨ρ⟩ (RA Δ ρ).
  Hypothesis ihcod : forall Δ a b (ρ : Δ ≤ Γ), [|- Δ] -> RA Δ ρ a b ->
    Reflects Δ (codL ΣA)[a .: (ρ >> ids)] (RB Δ ρ a b).

  Lemma SigRedTmEq_reflect : Reflects Γ A (SigRedTmEq ΣA RA RB).
  Proof.
    intros n n' _ _ tyn tyn' h.
    pose proof (conv_outTy _ _ _ _ ΣA) as hA.
    pose proof (ty_conv tyn hA) as hn; pose proof (ty_conv tyn' hA) as hn'.
    pose proof (convneu_conv h hA) as hc.
    assert (hnn : [Γ |- n ~ n : Sig (domL ΣA) (codL ΣA)])
      by (etransitivity; [exact hc|symmetry; exact hc]).
    assert (hnn' : [Γ |- n' ~ n' : Sig (domL ΣA) (codL ΣA)])
      by (etransitivity; [symmetry; exact hc|exact hc]).
    pose proof (wf_ctx _ _ _ _ ΣA) as wfΓ.
    (* The first projections. *)
    assert (hfst : forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
      RA Δ ρ (Fst n⟨ρ⟩) (Fst n'⟨ρ⟩)).
    { intros Δ ρ wfΔ; apply (ihdom Δ ρ wfΔ); [apply isLift_Fst|apply isLift_Fst| | |];
        rewrite ?wk_fst.
      - exact (ty_wk ρ wfΔ (ty_fst hn)).
      - exact (ty_wk ρ wfΔ (ty_fst hn')).
      - exact (convneu_wk ρ wfΔ (convneu_fst hc)). }
    (* The second projections. *)
    assert (hsnd : forall Δ (ρ : Δ ≤ Γ), [|- Δ] ->
      RB Δ ρ (Fst n⟨ρ⟩) (Fst n'⟨ρ⟩) (Snd n⟨ρ⟩) (Snd n'⟨ρ⟩)).
    { intros Δ ρ wfΔ.
      destruct (cod_conv_args _ _ _ _ _ ΣA RA RB hdom hcod ρ wfΔ
        (hfst Δ ρ wfΔ)) as [hcb].
      apply (ihcod Δ _ _ ρ wfΔ (hfst Δ ρ wfΔ)); [apply isLift_Snd|apply isLift_Snd
        | | |]; rewrite ?wk_fst, ?wk_snd.
      - pose proof (ty_wk ρ wfΔ (ty_snd hn)) as h'.
        rewrite subst1_wk in h'; exact h'.
      - pose proof (ty_wk ρ wfΔ (ty_snd hn')) as h'.
        rewrite subst1_wk in h'; rewrite ?wk_fst in hcb; exact (ty_conv h' hcb).
      - pose proof (convneu_wk ρ wfΔ (convneu_snd hc)) as h'.
        rewrite subst1_wk in h'; exact h'. }
    destruct (escapeTm (hdom Γ wk_id wfΓ) (hfst Γ wk_id wfΓ)) as [[_ _ hfc]].
    destruct (escapeTm (hcod Γ _ _ wk_id wfΓ (hfst Γ wk_id wfΓ))
      (hsnd Γ wk_id wfΓ)) as [[_ _ hsc]].
    rewrite (wk_id_ren_on Γ n), (wk_id_ren_on Γ n'),
      (wk_id_ren_on Γ (domL ΣA)) in hfc.
    rewrite (wk_id_ren_on Γ n), (wk_id_ren_on Γ n'), subst_wk_id in hsc.
    apply (Build_SigRedTmEq _ _ _ _ _ _ _ _ n n').
    all: try first [exact (redtmwf_refl hn)|exact (redtmwf_refl hn')
      |(apply NeLRPair; exact hnn)|(apply NeLRPair; exact hnn')
      |exact hfst|exact hsnd].
    apply (convtm_eta_sig (Sig := Sig)); [exact (domTyL _ _ _ _ ΣA)|exact (codTyL _ _ _ _ ΣA)
      |exact hn|constructor; exact hnn|exact hn'|constructor; exact hnn'
      |exact hfc|exact hsc].
  Qed.

End ReflecSig.

End NeutralParamProp.
