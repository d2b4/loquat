(** Derived rules of the generic typing interface of the systems built
    from LogRel-Coq that have Σ and identity types, generic over the
    terms, that compute a renaming or a substitution through a term
    former: the typing of an η-expansion, the congruence of
    abstraction, and application under a weakening. The rules of the
    identity function and of composition are LibLogRel.SigIdGenericComp.

    Source: Adapted from LogRel-Coq (Adjedj, Lennon-Bertrand, Maillard,
    Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/GenericTyping.v at commit 9ca549d: the lemmas
    typing_eta, lambda_cong, ty_app_ren, convneu_app_ren and
    redtmwf_appwk. Moved here from the copies of GenericDerivedComp.v
    and GenericConsequences.v in MLTTSigmaId, MLTTSigmaId_WeakJ,
    MLTTUniverses and MLTTTarget, with the terms
    made a parameter, the term formers found by instance resolution
    (LibLogRel.TermFormers) and the η-expansion App f⟨↑⟩ (Rel 0)
    written out, and the proofs by gen_typing, renToWk, asimpl and bsimpl
    written with the lemmas they use and the laws of
    LibLogRel.Syntax.PiLaws.

    System: LibLogRel. Layer: semantic metatheory.
    Dependencies: LibLogRel.Utils, LibLogRel.Tactics,
    LibLogRel.TermFormers, LibLogRel.JudgmentNotations,
    LibLogRel.GenericJudgments, LibLogRel.GenericProperties,
    LibLogRel.AutoSubst, LibLogRel.Syntax,
    the property classes of LibLogRel.TypingBaseProperties,
    LibLogRel.ConvTypeBaseProperties, LibLogRel.ConvTermBaseProperties,
    LibLogRel.ConvNeuBaseProperties, LibLogRel.RedTermBaseProperties,
    LibLogRel.SigIdTypeProperties, LibLogRel.SigIdTypingProperties,
    LibLogRel.SigIdConvTermProperties, LibLogRel.SigIdConvNeuProperties
    and LibLogRel.SigIdRedTermProperties, and
    LibLogRel.SigIdGenericConsequences, LibLogRel.SigIdGenericDerived
    and LibLogRel.SigIdGenericComp.

    License: MIT; adapted from LogRel-Coq, notice in
    docs/sources/licenses/LogRel-Coq.txt. *)

From Loquat.LibLogRel Require Import Utils Tactics TermFormers
  JudgmentNotations GenericProperties TypingBaseProperties
  ConvTypeBaseProperties ConvTermBaseProperties ConvNeuBaseProperties
  RedTermBaseProperties SigIdTypeProperties SigIdTypingProperties
  SigIdConvTermProperties SigIdConvNeuProperties SigIdRedTermProperties
  SigIdGenericConsequences SigIdGenericDerived SigIdGenericComp
  GenericJudgments.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws SubstitutionLaws
  ContextAccess RawWeakening WellWeakening WellWeakeningLemmas
  WeakeningSubstLemmas
  PiLaws FormerLaws.
Import UnscopedNotations.

(** Contexts as the systems write them. *)
Local Notation " Γ ,, d " := (@cons _ d Γ) (at level 20, d at next level).

Section SigIdGenericEta.

  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {SubstT : Subst1 (nat -> term) term term} {VarT : Var nat term}
    {Laws : RenamingLaws term} {SLaws : SubstitutionLaws term}
    {elimSuccHypTy : term -> term} {isPosType whne : term -> Type}
    {red : term -> term -> Set}
    `{U : HasU term} `{Rel : HasRel term} `{Prod : HasProd term}
    `{Lam : HasLam term} `{App : HasApp term} `{Nat : HasNat term}
    `{Zero : HasZero term} `{Succ : HasSucc term}
    `{NatElim : HasNatElim term} `{Empty : HasEmpty term}
    `{EmptyElim : HasEmptyElim term}
    `{Sig : HasSig term} `{Pair : HasPair term} `{Fst : HasFst term}
    `{Snd : HasSnd term} `{Id : HasId term} `{Refl : HasRefl term}
    `{IdElim : HasIdElim term}
    {PLaws : PiLaws (Rel := Rel) (Prod := Prod) (Lam := Lam) (App := App)}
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
    `{!RedTermBaseProperties (term := term) (red := red) (ta := ta)}
    `{!WfTypeProperties (term := term) (ta := ta)}
    `{!ConvTypeProperties (term := term) (ta := ta)}
    `{!TypingProperties (term := term) (elimSuccHypTy := elimSuccHypTy)
      (ta := ta)}
    `{!TypingUnivProperties (term := term) (U := U) (ta := ta)}
    `{!ConvTermProperties (term := term) (isPosType := isPosType)
      (ta := ta)}
    `{!ConvNeuProperties (term := term) (elimSuccHypTy := elimSuccHypTy)
      (ta := ta)}
    `{!RedTermProperties (term := term) (elimSuccHypTy := elimSuccHypTy)
      (ta := ta)}.

  (** The laws take the section's instance, which rewriting would not
      find by itself. *)
  Let Rel_ren := @Rel_ren _ _ _ _ _ _ _ PLaws.
  Let Rel_subst := @Rel_subst _ _ _ _ _ _ _ PLaws.
  Let App_ren := @App_ren _ _ _ _ _ _ _ PLaws.
  Let App_subst := @App_subst _ _ _ _ _ _ _ PLaws.
  Let Prod_ren := @Prod_ren _ _ _ _ _ _ _ PLaws.
  Let Lam_ren := @Lam_ren _ _ _ _ _ _ _ PLaws.
  Let Lam_subst := @Lam_subst _ _ _ _ _ _ _ PLaws.

  (** The variables of the formers are the substitutions' variables. *)
  Lemma Rel_ids n : Rel n = ids n.
  Proof.
    rewrite <- (ren_id (Rel n)), ren_as_subst.
    now rewrite Rel_subst.
  Qed.

  (** A term renamed under a binder by the shift, then substituted at
      the first variable by the first variable, is the term. *)
  Lemma up_shift_var (t : term) : t⟨up_ren ↑⟩[(Rel 0)..] = t.
  Proof.
    rewrite ren_as_subst, subst_comp, <- subst_ids.
    apply subst_ext; intros [|n]; cbn; rewrite subst_var; cbn.
    - apply Rel_ids.
    - reflexivity.
  Qed.

  (** A Π type under a well-formed weakening. *)
  Lemma prod_wk {Γ Δ A B} (ρ : Δ ≤ Γ) :
    (Prod A B)⟨ρ⟩ = Prod A⟨ρ⟩ B⟨wk_up A ρ⟩.
  Proof. exact (Prod_ren _ _ _). Qed.

  (** The weakening under a binder of a weakening by one type is the
      shift lifted under the binder. *)
  Lemma wk_up_wk1_ren {Γ A X} (u : term) :
    u⟨wk_up X (@wk1 _ _ _ Γ A)⟩ = u⟨up_ren ↑⟩.
  Proof.
    apply ren_ext; intros [|n]; [reflexivity|].
    cbn; rewrite wk_to_ren_id; reflexivity.
  Qed.

  Lemma ty_up1 {Γ A X u T} :
    [Γ |- A] -> [Γ |- X] -> [Γ ,, X |- u : T] ->
    [Γ ,, A ,, X⟨↑⟩ |- u⟨up_ren ↑⟩ : T⟨up_ren ↑⟩].
  Proof.
    intros HA HX Hu.
    assert (HAX : [Γ ,, A |- X⟨↑⟩]) by now eapply wft_wk1.
    assert (Hc : [|- Γ ,, A ,, X⟨@wk1 _ _ _ Γ A⟩]).
    { rewrite wk1_ren_on. eapply wfc_cons; [eapply wfc_wft|]; exact HAX. }
    pose proof (ty_wk (wk_up X (@wk1 _ _ _ Γ A)) Hc Hu) as Hw.
    rewrite !wk_up_wk1_ren, wk1_ren_on in Hw.
    exact Hw.
  Qed.

  Lemma typing_eta (Γ : list term) A B f :
    [Γ |- A] ->
    [Γ ,, A |- B] ->
    [Γ |- f : Prod A B] ->
    [Γ ,, A |- App f⟨↑⟩ (Rel 0) : B].
  Proof.
    intros ? ? Hf.
    assert (Hf' : [Γ ,, A |- f⟨↑⟩ : Prod A⟨↑⟩ B⟨up_ren ↑⟩])
      by (rewrite <- Prod_ren; now eapply ty_wk1).
    eapply typing_meta_conv.
    1: eapply ty_app; [exact Hf' | now eapply ty_var0].
    now rewrite up_shift_var.
  Qed.

  Lemma lambda_cong {Γ A A' B B' t t'} :
    [Γ |- A] ->
    [Γ |- A'] ->
    [Γ ,, A |- B] ->
    [Γ ,, A |- t : B] ->
    [Γ ,, A |- t' : B] ->
    [Γ ,, A' |- t' : B'] ->
    [Γ |- A ≅ A'] ->
    [Γ ,, A |- B ≅ B'] ->
    [Γ ,, A' |- B ≅ B'] ->
    [Γ ,, A |- t ≅ t' : B] ->
    [Γ |- Lam A t ≅ Lam A' t' : Prod A B].
  Proof.
    intros.
    assert (HA : [|- Γ ,, A]) by (eapply wfc_cons; [eapply wfc_wft|]; tea).
    apply convtm_eta; tea.
    - now eapply ty_lam.
    - constructor; tea. now eapply lrefl.
    - eapply ty_conv.
      1: now eapply ty_lam.
      symmetry. now eapply convty_prod.
    - constructor; tea.
    - rewrite !Lam_ren.
      eapply (convtm_exp (t' := t) (u' := t')).
      + eapply redtm_meta_conv.
        1: eapply redtm_beta.
        * now eapply wft_wk1.
        * now eapply ty_up1.
        * now eapply ty_var0.
        * now rewrite up_shift_var.
        * now rewrite up_shift_var.
      + eapply redtm_conv; [|now symmetry].
        eapply redtm_meta_conv.
        1: eapply redtm_beta.
        * now eapply wft_wk1.
        * now eapply ty_up1.
        * eapply ty_conv; [now eapply ty_var0|]. now eapply convty_wk1.
        * now rewrite up_shift_var.
        * now rewrite up_shift_var.
      + tea.
      + tea.
      + tea.
      + now eapply lrefl.
      + tea.
  Qed.

  Lemma ty_app_ren {Γ Δ A f a dom cod} (ρ : Δ ≤ Γ) :
    [Γ |- f : A] -> [Γ |- A ≅ Prod dom cod] -> [Δ |- a : dom⟨ρ⟩] ->
    [Δ |- App f⟨ρ⟩ a : cod[a .: ρ >> ids]].
  Proof.
    intros Hf HA Ha.
    rewrite (subst1_ren_wk_up (A := dom) ρ).
    eapply ty_app; [|exact Ha].
    rewrite <- prod_wk.
    eapply ty_wk; [now eapply wfc_ty|].
    now eapply ty_conv.
  Qed.

  Lemma convneu_app_ren {Γ Δ A f g a b dom cod} (ρ : Δ ≤ Γ) :
    [Γ |- f ~ g : A] ->
    [Γ |- A ≅ Prod dom cod] ->
    [Δ |- a ≅ b : dom⟨ρ⟩] ->
    [Δ |- App f⟨ρ⟩ a ~ App g⟨ρ⟩ b : cod[a .: ρ >> ids]].
  Proof.
    intros Hfg HA Hab.
    rewrite (subst1_ren_wk_up (A := dom) ρ).
    eapply convneu_app; [|exact Hab].
    rewrite <- prod_wk.
    eapply convneu_wk; [now eapply wfc_convtm|].
    now eapply convneu_conv.
  Qed.

  Lemma redtmwf_appwk {Γ Δ A B B' t u a} (ρ : Δ ≤ Γ) :
    [Γ |- t :⤳*: u : Prod A B] ->
    [Δ |- a : A⟨ρ⟩] ->
    B' = B⟨up_ren ρ⟩[a..] ->
    [Δ |- App t⟨ρ⟩ a :⤳*: App u⟨ρ⟩ a : B'].
  Proof.
    intros redtu Ha ->.
    pose proof (redtmwf_wk ρ (wfc_ty Ha) redtu) as Hw.
    assert (E : (Prod A B)⟨ρ⟩ = Prod A⟨ρ⟩ B⟨up_ren ρ⟩) by exact (Prod_ren _ _ _).
    rewrite E in Hw.
    now eapply redtmwf_app.
  Qed.

End SigIdGenericEta.
