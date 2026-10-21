(** The cases of the symmetry of D5's logical relation: the data of each
    case with its two sides swapped, and the term relation of each case
    flipped, transported to the swapped data.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Symmetry.v at commit 9ca549d, its
    symParamRedTy, symIsLRFun, symPiRedTmEq, symIsLRPair, symSigRedTmEq,
    symNe, symNatRedTmEq and symIdRedTmEq, with the relations of the
    domain and codomain flipped in place of their reducibility proofs.
    The file is D3's MLTTUniverses.LogicalRelation.SymmetryCases,
    unchanged but for its imports, which give D5's terms and
    judgments, and for naming the neutral case of identity types by its
    position, since D5's sums reuse the name neReq; the new cases are in
    MLTTTarget.LogicalRelation.SymmetryCasesUnitBoolSum.

    System: MLTTTarget. Layer: semantic metatheory.
    Dependencies: MLTTTarget.Syntax.All, MLTTTarget.GenericAll,
    MLTTTarget.LogicalRelation.Definition.Def, Stdlib.

    License: MIT. *)

From Stdlib Require Import CRelationClasses.
From Loquat.MLTTTarget.Syntax Require Import All.
From Loquat.MLTTTarget Require Import GenericAll.
From Loquat.MLTTTarget.LogicalRelation.Definition Require Import Def.

Section SymmetryCases.
  Context `{GenericTypingProperties}.

  (** ** Universes *)

  Definition URedTy_sym {l Γ A B} (h : URedTy l Γ A B) : URedTy l Γ B A :=
    {| URedTy_level := URedTy_level h ; URedTy_lt := URedTy_lt h ;
       URedTy_redL := URedTy_redR h ; URedTy_redR := URedTy_redL h |}.

  Lemma UCodeEq_sym {j Γ t u} : UCodeEq j Γ t u -> UCodeEq j Γ u t.
  Proof.
    intros [redL redR eq].
    apply Build_UCodeEq with (redL := redR) (redR := redL); symmetry; exact eq.
  Qed.

  Lemma URedTmEq_sym {rec : RedRel} {j Γ t u} :
    (forall Γ A B R, rec Γ A B R -> exists R', rec Γ B A R') ->
    URedTmEq rec j Γ t u -> URedTmEq rec j Γ u t.
  Proof.
    intros hrec [code rel]; constructor.
    - intros n; exact (UCodeEq_sym (code n)).
    - intros n m; destruct (rel m n) as [R hR]; exact (hrec _ _ _ _ hR).
  Qed.

  (** ** Neutral types *)

  Definition neRedTy_sym {Γ A B} (h : neRedTy Γ A B) : neRedTy Γ B A :=
    {| neRedTy_tyL := neRedTy_tyR _ _ _ h ; neRedTy_tyR := neRedTy_tyL _ _ _ h ;
       neRedTy_redL := neRedTy_redR _ _ _ h ;
       neRedTy_redR := neRedTy_redL _ _ _ h ;
       neRedTy_liftL := neRedTy_liftR _ _ _ h ;
       neRedTy_liftR := neRedTy_liftL _ _ _ h ;
       neRedTy_levelL := neRedTy_levelR _ _ _ h ;
       neRedTy_neL := neRedTy_neR _ _ _ h ;
       neRedTy_levelR := neRedTy_levelL _ _ _ h ;
       neRedTy_neR := neRedTy_neL _ _ _ h ;
       neRedTy_eq := symmetry (neRedTy_eq _ _ _ h) |}.

  Lemma neRedTmEq_sym {Γ T T' t u} :
    [Γ |- T ≅ T'] -> neRedTmEq Γ T t u -> neRedTmEq Γ T' u t.
  Proof.
    intros hT [tL tR redt redu htu].
    apply Build_neRedTmEq with (termL := tR) (termR := tL);
      [eapply redtmwf_conv; eassumption|eapply redtmwf_conv; eassumption|].
    eapply convneu_conv; [symmetry; exact htu|exact hT].
  Qed.

  (** ** Dependent products and sums *)

  Definition ParamRedTy_sym {T Γ A B} (P : ParamRedTy T Γ A B) :
    ParamRedTy T Γ B A :=
    {| domL := domR P ; domR := domL P ; codL := codR P ; codR := codL P ;
       redL := redR _ _ _ _ P ; redR := redL _ _ _ _ P ;
       domTyL := domTyR _ _ _ _ P ; codTyL := codTyR _ _ _ _ P ;
       domTyR := domTyL _ _ _ _ P ; codTyR := codTyL _ _ _ _ P ;
       eqdom := symmetry (eqdom _ _ _ _ P) ; eq := symmetry (eq _ _ _ _ P) |}.

  (** The flipped relations of the domain and of the codomain. *)
  Definition DomRel_sym {Γ} (RA : DomRel Γ) : DomRel Γ :=
    fun Δ ρ a b => RA Δ ρ b a.

  Definition CodRel_sym {Γ} (RB : CodRel Γ) : CodRel Γ :=
    fun Δ ρ a b t u => RB Δ ρ b a u t.

  Lemma isLRFun_sym {Γ A B} (ΠA : ParamRedTy tProd Γ A B) RA RB f :
    isLRFun ΠA RA RB f ->
    isLRFun (ParamRedTy_sym ΠA) (DomRel_sym RA) (CodRel_sym RB) f.
  Proof.
    intros [A' t hA' hc hbody|f' hf].
    - constructor; [exact hA'| |].
      + cbn; etransitivity; [symmetry; apply eqdom|exact hc].
      + intros Δ a b ρ hΔ hab; exact (hbody Δ b a ρ hΔ hab).
    - constructor; eapply convneu_conv; [exact hf|apply eq].
  Qed.

  Lemma PiRedTmEq_sym {Γ A B} (ΠA : ParamRedTy tProd Γ A B) RA RB t u :
    PiRedTmEq ΠA RA RB u t ->
    PiRedTmEq (ParamRedTy_sym ΠA) (DomRel_sym RA) (CodRel_sym RB) t u.
  Proof.
    intros [nfL nfR redu redt funu funt htu happ].
    apply Build_PiRedTmEq with (nfL := nfR) (nfR := nfL).
    1,2: eapply redtmwf_conv; [eassumption|apply eq].
    1,2: apply isLRFun_sym; assumption.
    - eapply convtm_conv; [symmetry; exact htu|apply eq].
    - intros Δ a b ρ hΔ hab; exact (happ Δ b a ρ hΔ hab).
  Qed.

  (** A pair's codomain on the right needs the conversion of the two
      codomains at its first component, which the relation's escape
      gives; it is a hypothesis here. *)
  Lemma isLRPair_sym {Γ A B} (ΣA : ParamRedTy tSig Γ A B) RA RB p :
    (forall a, (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> RA Δ ρ a⟨ρ⟩ a⟨ρ⟩) ->
      inhabited ([Γ |- (codL ΣA)[a..] ≅ (codR ΣA)[a..]])) ->
    isLRPair ΣA RA RB p ->
    isLRPair (ParamRedTy_sym ΣA) (DomRel_sym RA) (CodRel_sym RB) p.
  Proof.
    intros hcod [A' B' a b hA' hc hB' hcc ha hb|p' hp].
    - destruct (hcod a ha) as [hab].
      constructor; [exact hA'| |exact hB'| |exact ha|exact hb]; cbn.
      + etransitivity; [symmetry; apply eqdom|exact hc].
      + etransitivity; [symmetry; exact hab|exact hcc].
    - constructor; eapply convneu_conv; [exact hp|apply eq].
  Qed.

  Lemma SigRedTmEq_sym {Γ A B} (ΣA : ParamRedTy tSig Γ A B) RA RB t u :
    (forall a, (forall Δ (ρ : Δ ≤ Γ), [|- Δ] -> RA Δ ρ a⟨ρ⟩ a⟨ρ⟩) ->
      inhabited ([Γ |- (codL ΣA)[a..] ≅ (codR ΣA)[a..]])) ->
    SigRedTmEq ΣA RA RB u t ->
    SigRedTmEq (ParamRedTy_sym ΣA) (DomRel_sym RA) (CodRel_sym RB) t u.
  Proof.
    intros hcod [nfL nfR redu redt pairu pairt htu hfst hsnd].
    apply Build_SigRedTmEq with (nfL := nfR) (nfR := nfL).
    1,2: eapply redtmwf_conv; [eassumption|apply eq].
    1,2: apply isLRPair_sym; assumption.
    - eapply convtm_conv; [symmetry; exact htu|apply eq].
    - intros Δ ρ hΔ; exact (hfst Δ ρ hΔ).
    - intros Δ ρ hΔ; exact (hsnd Δ ρ hΔ).
  Qed.

  (** ** Natural numbers and the empty type *)

  Definition NatRedTy_sym {Γ A B} (h : NatRedTy Γ A B) : NatRedTy Γ B A :=
    {| NatRedTy_redL := NatRedTy_redR _ _ _ h ;
       NatRedTy_redR := NatRedTy_redL _ _ _ h |}.

  Lemma NatRedTmEq_sym {Γ t u} : NatRedTmEq Γ t u -> NatRedTmEq Γ u t.
  Proof.
    revert t u; apply (NatRedTmEq_mut_ind Γ (fun t u _ => NatRedTmEq Γ u t)
      (fun t u _ => NatPropEq Γ u t)).
    - intros t u nfL nfR redt redu htu hp ih.
      apply Build_NatRedTmEq with (nfL := nfR) (nfR := nfL);
        [exact redu|exact redt|symmetry; exact htu|exact ih].
    - constructor.
    - intros n n' h ih; constructor; exact ih.
    - intros n n' hn hn' hnn'; constructor 3;
        [exact hn'|exact hn|symmetry; exact hnn'].
  Qed.

  Definition EmptyRedTy_sym {Γ A B} (h : EmptyRedTy Γ A B) : EmptyRedTy Γ B A :=
    {| EmptyRedTy_redL := EmptyRedTy_redR _ _ _ h ;
       EmptyRedTy_redR := EmptyRedTy_redL _ _ _ h |}.

  Lemma EmptyRedTmEq_sym {Γ t u} : EmptyRedTmEq Γ t u -> EmptyRedTmEq Γ u t.
  Proof.
    intros [nfL nfR redt redu ht hu htu].
    apply Build_EmptyRedTmEq with (nfL := nfR) (nfR := nfL); try assumption.
    symmetry; exact htu.
  Qed.

  (** ** Identity types *)

  Definition IdRedTy_sym {Γ A B} (h : IdRedTy Γ A B) : IdRedTy Γ B A :=
    {| IdRedTy_tyL := IdRedTy_tyR h ; IdRedTy_tyR := IdRedTy_tyL h ;
       IdRedTy_lhsL := IdRedTy_lhsR h ; IdRedTy_lhsR := IdRedTy_lhsL h ;
       IdRedTy_rhsL := IdRedTy_rhsR h ; IdRedTy_rhsR := IdRedTy_rhsL h ;
       IdRedTy_redL := IdRedTy_redR _ _ _ h ;
       IdRedTy_redR := IdRedTy_redL _ _ _ h ;
       IdRedTy_eq := symmetry (IdRedTy_eq _ _ _ h) |}.

  Lemma PER_flip (RT : term -> term -> Prop) :
    RelationClasses.PER RT -> RelationClasses.PER (fun a b => RT b a).
  Proof.
    intros hRT; split.
    - intros x y h; apply RelationClasses.PER_Symmetric; exact h.
    - intros x y z h h'; eapply RelationClasses.PER_Transitive; eassumption.
  Qed.

  Section Id.
    Context {Γ A B} (IA : IdRedTy Γ A B) (RT : term -> term -> Prop)
      (hPER : RelationClasses.PER RT)
      (hlhs : RT (IdRedTy_lhsL IA) (IdRedTy_lhsR IA))
      (hrhs : RT (IdRedTy_rhsL IA) (IdRedTy_rhsR IA))
      (hty : [Γ |- IdRedTy_tyL IA ≅ IdRedTy_tyR IA]).

    (** A term related to one side is related to the other. *)
    Lemma RT_swap {x y y'} : RT y y' -> RT y x -> RT x y'.
    Proof.
      intros hy hx; eapply RelationClasses.PER_Transitive;
        [apply RelationClasses.PER_Symmetric; exact hx|exact hy].
    Qed.

    Lemma IdPropEq_sym {t u} :
      IdPropEq IA RT u t ->
      IdPropEq (IdRedTy_sym IA) (fun a b => RT b a) t u.
    Proof.
      intros [A' A'' x x' hA' hA'' hx hx' hc hc' hl hl' hr hr'|n n' hn hn' hnn'].
      - apply reflReq; cbn; try assumption.
        1,2: etransitivity; [symmetry; exact hty|assumption].
        all: eapply RT_swap; eassumption.
      - constructor 2; cbn.
        1,2: eapply ty_conv; [eassumption|apply IdRedTy_eq].
        eapply convneu_conv; [symmetry; exact hnn'|apply IdRedTy_eq].
    Qed.

    Lemma IdRedTmEq_sym {t u} :
      IdRedTmEq IA RT u t ->
      IdRedTmEq (IdRedTy_sym IA) (fun a b => RT b a) t u.
    Proof.
      intros [nfL nfR redu redt htu hp].
      apply Build_IdRedTmEq with (nfL := nfR) (nfR := nfL); cbn.
      1,2: eapply redtmwf_conv; [eassumption|apply IdRedTy_eq].
      - eapply convtm_conv; [symmetry; exact htu|apply IdRedTy_eq].
      - apply IdPropEq_sym; exact hp.
    Qed.

  End Id.

End SymmetryCases.
