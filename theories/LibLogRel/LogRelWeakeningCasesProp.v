(** The cases of the Prop-valued logical relations of D3 and D5 under a
    well-formed weakening, but for Π and Σ, generic over the terms: the
    reducibility data of universes, neutral types, natural numbers, the
    empty type and identity types, and their term relations, weakened.
    The renaming laws of the formers these cases name are the small
    classes below, which each system instantiates by computation on its
    terms; the universe at each level and the lift and decoding take
    theirs from LibLogRel.Syntax.FormerLaws and LibLogRel.Syntax.Lifts.

    Source: Written here, following LogRel-Coq (Adjedj, Lennon-Bertrand,
    Maillard, Pédrot and Pujet, Martin-Löf à la Coq, CPP 2024), file
    theories/LogicalRelation/Weakening.v at commit 9ca549d: wkU,
    wkURedTerm, the weakening of neutral types and of natural numbers,
    and wkIdRedTy with the weakening of its terms, here over term
    relations in place of reducibility packs. Moved here from the copies
    of D3's LogicalRelation/WeakeningCases.v in MLTTUniverses and
    MLTTTarget, with the terms made a parameter and the renaming of the
    formers, of the test for a code and of the test for a lift made
    class hypotheses.

    System: LibLogRel. Layer: semantic metatheory.

    License: MIT. *)

From Loquat.LibLogRel Require Import TermFormers JudgmentNotations GenericJudgments
  TypingBaseProperties ConvTypeBaseProperties ConvTermBaseProperties
  ConvNeuBaseProperties RedTypeProperties RedTermBaseProperties LogRelPreludeProp
  LogRelUniverseProp LogRelNeutralProp LogRelNatProp LogRelEmptyProp LogRelIdProp.
From Loquat.LibLogRel.AutoSubst Require Import core unscoped SubstNotations.
From Loquat.LibLogRel.Syntax Require Import RenamingLaws WellWeakening Lifts FormerLaws.

(** ** Renaming laws of the formers *)

(** A closed former is unchanged by renaming. *)
Class ClosedRen {term : Set} `{RenT : Ren1 (nat -> nat) term term} (t : term) :=
  closed_ren (ρ : nat -> nat) : t⟨ρ⟩ = t.

(** Renaming goes under a former of one, two or three arguments. *)
Class UnaryRen {term : Set} `{RenT : Ren1 (nat -> nat) term term}
  (f : term -> term) :=
  unary_ren a (ρ : nat -> nat) : (f a)⟨ρ⟩ = f a⟨ρ⟩.
Class BinaryRen {term : Set} `{RenT : Ren1 (nat -> nat) term term}
  (f : term -> term -> term) :=
  binary_ren a b (ρ : nat -> nat) : (f a b)⟨ρ⟩ = f a⟨ρ⟩ b⟨ρ⟩.
Class TernaryRen {term : Set} `{RenT : Ren1 (nat -> nat) term term}
  (f : term -> term -> term -> term) :=
  ternary_ren a b c (ρ : nat -> nat) : (f a b c)⟨ρ⟩ = f a⟨ρ⟩ b⟨ρ⟩ c⟨ρ⟩.

(** The renaming of a code is a code, and renaming does not change
    whether a term is a lift. *)
Class CodeRen {term : Set} `{RenT : Ren1 (nat -> nat) term term}
  (isCode : term -> Set) :=
  code_ren a (ρ : nat -> nat) : isCode a -> isCode a⟨ρ⟩.
Class LiftTestRen {term : Set} `{RenT : Ren1 (nat -> nat) term term}
  (isLift : term -> bool) :=
  lift_test_ren t (ρ : nat -> nat) : isLift t⟨ρ⟩ = isLift t.

Section WeakeningCases.
  Context {term : Set} {RenT : Ren1 (nat -> nat) term term}
    {Laws : RenamingLaws term} {SubstT : Subst1 (nat -> term) term term}
    {whne : term -> Type} {red : term -> term -> Set}
    {U : nat -> term} {isCode : term -> Set} {El : HasEl term} {Lift : HasLift term}
    {isLift : term -> bool} {Nat Zero : term} {Succ : term -> term} {Empty : term}
    {Id : term -> term -> term -> term} {Refl : term -> term -> term}
    `{ta : tag}
    `{!WfContext term ta} `{!WfType term ta} `{!Typing term ta}
    `{!ConvType term ta} `{!ConvTerm term ta} `{!ConvNeuConv term ta}
    `{!RedType term ta} `{!RedTerm term ta}
    `{!WfTypeBaseProperties (term := term) (ta := ta)}
    `{!TypingBaseProperties (term := term) (ta := ta)}
    `{!ConvTypeBaseProperties (term := term) (ta := ta)}
    `{!ConvTermBaseProperties (term := term) (ta := ta)}
    `{!ConvNeuBaseProperties (term := term) (whne := whne) (ta := ta)}
    `{!RedTypeProperties (term := term) (red := red) (ta := ta)}
    `{!RedTermBaseProperties (term := term) (red := red) (ta := ta)}
    `{!FormerLaws (term := term) (Sort := U)}
    `{!LiftLaws (term := term) (Lift := Lift) (El := El)}
    `{!UnaryRen (term := term) El}
    `{!CodeRen (term := term) isCode} `{!LiftTestRen (term := term) isLift}
    `{!ClosedRen (term := term) Nat} `{!ClosedRen (term := term) Zero}
    `{!UnaryRen (term := term) Succ} `{!ClosedRen (term := term) Empty}
    `{!TernaryRen (term := term) Id} `{!BinaryRen (term := term) Refl}.

  Variables (Γ Δ : list term) (ρ : Δ ≤ Γ) (wfΔ : [|- Δ]).

  (** The weakenings of the judgments, at a type that renaming
      rewrites. *)
  Lemma redtywf_wk_to {A B B'} :
    B⟨ρ⟩ = B' -> [Γ |- A :⤳*: B] -> [Δ |- A⟨ρ⟩ :⤳*: B'].
  Proof.
    intros <- []; constructor; [now eapply wft_wk|now eapply redty_wk].
  Qed.

  Lemma redtmwf_wk_to {t u A A'} :
    A⟨ρ⟩ = A' -> [Γ |- t :⤳*: u : A] -> [Δ |- t⟨ρ⟩ :⤳*: u⟨ρ⟩ : A'].
  Proof. intros <- h; exact (redtmwf_wk ρ wfΔ h). Qed.

  Lemma ty_wk_to {t A A'} : A⟨ρ⟩ = A' -> [Γ |- t : A] -> [Δ |- t⟨ρ⟩ : A'].
  Proof. intros <- h; exact (ty_wk ρ wfΔ h). Qed.

  Lemma convty_wk_to {A B A' B'} :
    A⟨ρ⟩ = A' -> B⟨ρ⟩ = B' -> [Γ |- A ≅ B] -> [Δ |- A' ≅ B'].
  Proof. intros <- <- h; exact (convty_wk ρ wfΔ h). Qed.

  Lemma convtm_wk_to {t u A A'} :
    A⟨ρ⟩ = A' -> [Γ |- t ≅ u : A] -> [Δ |- t⟨ρ⟩ ≅ u⟨ρ⟩ : A'].
  Proof. intros <- h; exact (convtm_wk ρ wfΔ h). Qed.

  Lemma convneu_wk_to {t u A A'} :
    A⟨ρ⟩ = A' -> [Γ |- t ~ u : A] -> [Δ |- t⟨ρ⟩ ~ u⟨ρ⟩ : A'].
  Proof. intros <- h; exact (convneu_wk ρ wfΔ h). Qed.

  (** ** Universes *)

  Definition URedTy_wk {l A B} (h : URedTy (U := U) l Γ A B) :
    URedTy (U := U) l Δ A⟨ρ⟩ B⟨ρ⟩ :=
    {| URedTy_level := URedTy_level h; URedTy_lt := URedTy_lt h;
       URedTy_redL := redtywf_wk_to (Sort_ren _ _) (URedTy_redL h);
       URedTy_redR := redtywf_wk_to (Sort_ren _ _) (URedTy_redR h) |}.

  Definition URedTm_wk {j t} (h : URedTm (U := U) (isCode := isCode) j Γ t) :
    URedTm (U := U) (isCode := isCode) j Δ t⟨ρ⟩ :=
    {| URedTm_te := (URedTm_te _ _ _ h)⟨ρ⟩;
       URedTm_red := redtmwf_wk_to (Sort_ren _ _) (URedTm_red _ _ _ h);
       URedTm_code := code_ren _ _ (URedTm_code _ _ _ h) |}.

  (** Reducibly equal codes stay so, when the relation of their level
      is stable under the weakening. *)
  Lemma UCodeEq_wk {j t u} :
    UCodeEq (U := U) (isCode := isCode) j Γ t u ->
    UCodeEq (U := U) (isCode := isCode) j Δ t⟨ρ⟩ u⟨ρ⟩.
  Proof.
    intros [redL redR eq].
    apply (Build_UCodeEq _ _ _ _ (URedTm_wk redL) (URedTm_wk redR)).
    exact (convtm_wk_to (Sort_ren _ _) eq).
  Qed.

  Lemma URedTmEq_wk {rec rec' : RedRel term} {j t u} :
    (forall A B R, rec Γ A B R -> exists R', rec' Δ A⟨ρ⟩ B⟨ρ⟩ R') ->
    URedTmEq (U := U) (isCode := isCode) (El := El) rec j Γ t u ->
    URedTmEq (U := U) (isCode := isCode) (El := El) rec' j Δ t⟨ρ⟩ u⟨ρ⟩.
  Proof.
    intros hrec [code rel]; constructor.
    - intros n; rewrite <- !(lifts_wk n _ ρ); exact (UCodeEq_wk (code n)).
    - intros n m; rewrite <- (el_lifts_wk n t ρ), <- (el_lifts_wk m u ρ).
      destruct (rel n m) as [R hR].
      exact (hrec _ _ _ hR).
  Qed.

  (** ** Neutral types *)

  Definition neRedTy_wk {A B} (neA : neRedTy (El := El) (isLift := isLift) (U := U) Γ A B) :
    neRedTy (El := El) (isLift := isLift) (U := U) Δ A⟨ρ⟩ B⟨ρ⟩.
  Proof.
    destruct neA as [tyL tyR redL redR liftL liftR jL neL jR neR eq].
    refine {| neRedTy_tyL := tyL⟨ρ⟩; neRedTy_tyR := tyR⟨ρ⟩;
      neRedTy_levelL := jL; neRedTy_levelR := jR |}.
    - exact (redtywf_wk_to (unary_ren _ _) redL).
    - exact (redtywf_wk_to (unary_ren _ _) redR).
    - exact (eq_trans (lift_test_ren _ _) liftL).
    - exact (eq_trans (lift_test_ren _ _) liftR).
    - exact (convneu_wk_to (Sort_ren _ _) neL).
    - exact (convneu_wk_to (Sort_ren _ _) neR).
    - exact (convty_wk_to (unary_ren _ _) (unary_ren _ _) eq).
  Defined. (* data: a witness in Type; matches and projections on it reduce *)

  Lemma neRedTy_ty_wk {A B} (neA : neRedTy (El := El) (isLift := isLift) (U := U) Γ A B) :
    neRedTy_ty (neRedTy_wk neA) = (neRedTy_ty neA)⟨ρ⟩.
  Proof. destruct neA; symmetry; exact (unary_ren _ _). Qed.

  Lemma neRedTmEq_wk {ty t u} :
    neRedTmEq Γ ty t u -> neRedTmEq Δ ty⟨ρ⟩ t⟨ρ⟩ u⟨ρ⟩.
  Proof.
    intros [tL tR redL redR eq].
    exact (Build_neRedTmEq _ _ _ _ tL⟨ρ⟩ tR⟨ρ⟩ (redtmwf_wk ρ wfΔ redL)
      (redtmwf_wk ρ wfΔ redR) (convneu_wk ρ wfΔ eq)).
  Qed.

  (** ** Natural numbers and the empty type *)

  Definition NatRedTy_wk {A B} (h : NatRedTy (Nat := Nat) Γ A B) :
    NatRedTy (Nat := Nat) Δ A⟨ρ⟩ B⟨ρ⟩ :=
    {| NatRedTy_redL := redtywf_wk_to (closed_ren _) (NatRedTy_redL _ _ _ h);
       NatRedTy_redR := redtywf_wk_to (closed_ren _) (NatRedTy_redR _ _ _ h) |}.

  Lemma NatRedTmEq_wk {t u} :
    NatRedTmEq (Nat := Nat) (Zero := Zero) (Succ := Succ) Γ t u ->
    NatRedTmEq (Nat := Nat) (Zero := Zero) (Succ := Succ) Δ t⟨ρ⟩ u⟨ρ⟩.
  Proof.
    revert t u.
    apply (NatRedTmEq_mut_ind Γ
      (fun t u _ => NatRedTmEq (Nat := Nat) (Zero := Zero) (Succ := Succ) Δ t⟨ρ⟩ u⟨ρ⟩)
      (fun t u _ => NatPropEq (Nat := Nat) (Zero := Zero) (Succ := Succ) Δ t⟨ρ⟩ u⟨ρ⟩)).
    - intros t u nfL nfR redL redR eq prop ihprop.
      exact (Build_NatRedTmEq _ nfL⟨ρ⟩ nfR⟨ρ⟩ (redtmwf_wk_to (closed_ren _) redL)
        (redtmwf_wk_to (closed_ren _) redR) (convtm_wk_to (closed_ren _) eq) ihprop).
    - assert (e : Zero⟨ρ⟩ = Zero) by apply closed_ren.
      rewrite e; constructor.
    - intros n n' hn ihn.
      assert (e : forall n, (Succ n)⟨ρ⟩ = Succ n⟨ρ⟩) by (intros; apply unary_ren).
      rewrite !e; exact (succReq _ ihn).
    - intros n n' tyn tyn' hn.
      constructor; [exact (ty_wk_to (closed_ren _) tyn)|exact (ty_wk_to (closed_ren _) tyn')
        |exact (convneu_wk_to (closed_ren _) hn)].
  Qed.

  Definition EmptyRedTy_wk {A B} (h : EmptyRedTy (Empty := Empty) Γ A B) :
    EmptyRedTy (Empty := Empty) Δ A⟨ρ⟩ B⟨ρ⟩ :=
    {| EmptyRedTy_redL := redtywf_wk_to (closed_ren _) (EmptyRedTy_redL _ _ _ h);
       EmptyRedTy_redR := redtywf_wk_to (closed_ren _) (EmptyRedTy_redR _ _ _ h) |}.

  Lemma EmptyRedTmEq_wk {t u} :
    EmptyRedTmEq (Empty := Empty) Γ t u -> EmptyRedTmEq (Empty := Empty) Δ t⟨ρ⟩ u⟨ρ⟩.
  Proof.
    intros [nfL nfR redL redR tyL tyR eq].
    econstructor; [exact (redtmwf_wk_to (closed_ren _) redL)
      |exact (redtmwf_wk_to (closed_ren _) redR)
      |exact (ty_wk_to (closed_ren _) tyL)|exact (ty_wk_to (closed_ren _) tyR)
      |exact (convneu_wk_to (closed_ren _) eq)].
  Qed.

  (** ** Identity types *)

  Definition IdRedTy_wk {A B} (IA : IdRedTy (Id := Id) Γ A B) :
    IdRedTy (Id := Id) Δ A⟨ρ⟩ B⟨ρ⟩ :=
    {| IdRedTy_tyL := (IdRedTy_tyL IA)⟨ρ⟩; IdRedTy_tyR := (IdRedTy_tyR IA)⟨ρ⟩;
       IdRedTy_lhsL := (IdRedTy_lhsL IA)⟨ρ⟩; IdRedTy_lhsR := (IdRedTy_lhsR IA)⟨ρ⟩;
       IdRedTy_rhsL := (IdRedTy_rhsL IA)⟨ρ⟩; IdRedTy_rhsR := (IdRedTy_rhsR IA)⟨ρ⟩;
       IdRedTy_redL := redtywf_wk_to (ternary_ren _ _ _ _) (IdRedTy_redL _ _ _ IA);
       IdRedTy_redR := redtywf_wk_to (ternary_ren _ _ _ _) (IdRedTy_redR _ _ _ IA);
       IdRedTy_eq := convty_wk_to (ternary_ren _ _ _ _) (ternary_ren _ _ _ _)
         (IdRedTy_eq _ _ _ IA) |}.

  Lemma IdRedTmEq_wk {A B} (IA : IdRedTy (Id := Id) Γ A B) (RT RT' : term -> term -> Prop) :
    (forall t u, RT t u -> RT' t⟨ρ⟩ u⟨ρ⟩) ->
    forall t u, IdRedTmEq (Refl := Refl) IA RT t u ->
      IdRedTmEq (Refl := Refl) (IdRedTy_wk IA) RT' t⟨ρ⟩ u⟨ρ⟩.
  Proof.
    intros hRT t u [nfL nfR redL redR eq prop].
    econstructor; [exact (redtmwf_wk_to (ternary_ren _ _ _ _) redL)
      |exact (redtmwf_wk_to (ternary_ren _ _ _ _) redR)
      |exact (convtm_wk_to (ternary_ren _ _ _ _) eq)|].
    destruct prop as [A' A'' x x' hA' hA'' hx hx' eA eA' hl hl' hr hr'
      |n n' tyn tyn' hn].
    - assert (e : forall a b, (Refl a b)⟨ρ⟩ = Refl a⟨ρ⟩ b⟨ρ⟩)
        by (intros; apply binary_ren).
      rewrite !e; constructor; cbn.
      + exact (wft_wk ρ wfΔ hA').
      + exact (wft_wk ρ wfΔ hA'').
      + exact (ty_wk ρ wfΔ hx).
      + exact (ty_wk ρ wfΔ hx').
      + exact (convty_wk ρ wfΔ eA).
      + exact (convty_wk ρ wfΔ eA').
      + apply hRT; exact hl.
      + apply hRT; exact hl'.
      + apply hRT; exact hr.
      + apply hRT; exact hr'.
    - constructor; [exact (ty_wk_to (ternary_ren _ _ _ _) tyn)
        |exact (ty_wk_to (ternary_ren _ _ _ _) tyn')
        |exact (convneu_wk_to (ternary_ren _ _ _ _) hn)].
  Qed.

End WeakeningCases.
