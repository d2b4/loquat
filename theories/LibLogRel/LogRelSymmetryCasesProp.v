(** The cases of the symmetry of the Prop-valued logical relations of
    D3 and D5 but Π and Σ (LogRelSymmetryParamProp.v), generic over the
    terms: the data of each case with its two sides swapped, and the
    term relation of each case flipped, transported to the swapped
    data.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Symmetry.v at commit 9ca549d, its
    symNe, symNatRedTmEq and symIdRedTmEq. Moved here from the copies of D3's LogicalRelation/SymmetryCases.v
    in MLTTUniverses and MLTTTarget, with the terms made a parameter.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Stdlib Require Import CRelationClasses.
From Loquat.LibLogRel Require Import TermFormers JudgmentNotations
  TypingBaseProperties ConvTypeBaseProperties ConvTermBaseProperties
  ConvNeuBaseProperties RedTermBaseProperties LogRelPreludeProp
  LogRelUniverseProp LogRelNeutralProp LogRelNatProp
  LogRelEmptyProp LogRelIdProp.
From Loquat.LibLogRel.AutoSubst Require Import unscoped.

Section SymmetryCases.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {whne : term -> Type} {red : term -> term -> Set}
    {U : nat -> term} {isCode : term -> Set} {El : term -> term} {Lift : HasLift term}
    {isLift : term -> bool} {Nat Zero : term} {Succ : term -> term} {Empty : term}
    {Id : term -> term -> term -> term} {Refl : term -> term -> term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}
    `{!TypingBaseProperties (term := term) (ta := ta)}
    `{!ConvTypeBaseProperties (term := term) (ta := ta)}
    `{!ConvTermBaseProperties (term := term) (ta := ta)}
    `{!ConvNeuBaseProperties (term := term) (whne := whne) (ta := ta)}
    `{!RedTermBaseProperties (term := term) (red := red) (ta := ta)}.

  Local Notation URedTy := (URedTy (U := U)).
  Local Notation UCodeEq := (UCodeEq (U := U) (isCode := isCode)).
  Local Notation URedTmEq := (URedTmEq (U := U) (isCode := isCode) (El := El)).
  Local Notation neRedTy := (neRedTy (El := El) (isLift := isLift) (U := U)).
  Local Notation NatRedTy := (NatRedTy (Nat := Nat)).
  Local Notation NatRedTmEq := (NatRedTmEq (Nat := Nat) (Zero := Zero) (Succ := Succ)).
  Local Notation NatPropEq := (NatPropEq (Nat := Nat) (Zero := Zero) (Succ := Succ)).
  Local Notation EmptyRedTy := (EmptyRedTy (Empty := Empty)).
  Local Notation EmptyRedTmEq := (EmptyRedTmEq (Empty := Empty)).
  Local Notation IdRedTy := (IdRedTy (Id := Id)).
  Local Notation IdPropEq := (IdPropEq (Id := Id) (Refl := Refl)).
  Local Notation IdRedTmEq := (IdRedTmEq (Id := Id) (Refl := Refl)).

  (** ** Universes *)

  Definition URedTy_sym {l Γ A B} (h : URedTy l Γ A B) : URedTy l Γ B A :=
    {| URedTy_level := URedTy_level h ; URedTy_lt := URedTy_lt h ;
       URedTy_redL := URedTy_redR h ; URedTy_redR := URedTy_redL h |}.

  Lemma UCodeEq_sym {j Γ t u} : UCodeEq j Γ t u -> UCodeEq j Γ u t.
  Proof.
    intros [redL redR eq].
    apply Build_UCodeEq with (redL := redR) (redR := redL); symmetry; exact eq.
  Qed.

  Lemma URedTmEq_sym {rec : RedRel term} {j Γ t u} :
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
      - apply neReq; cbn.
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
